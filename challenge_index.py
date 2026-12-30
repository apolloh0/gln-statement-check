#!/usr/bin/env python3
"""Index Challenge.lean declarations and compute textual dependency closures.

Textual, heuristic: namespaces, sections, `open`, dotted names and
generalized field notation are approximated. Typeclass-instance dependencies
are NOT captured. Use for navigation, not as a proof of anything.
"""
import re, sys, json, pickle, collections

KW = ("def", "abbrev", "structure", "class", "inductive", "theorem", "lemma",
      "instance", "alias", "irreducible_def", "opaque", "axiom")
MODS = ("noncomputable", "private", "protected", "nonrec", "unsafe", "partial",
        "scoped", "local")
CONT = ("|", "where", "deriving", "termination_by", "decreasing_by", ")", "}", "⟩", "]")
IDENT = re.compile(r"[A-Za-z_\u00C0-\u024F\u0370-\u03FF\u1D00-\u1DBF\u2100-\u214F\U0001D49C-\U0001D7FF][\w\u00C0-\u024F\u0370-\u03FF\u1D00-\u1DBF\u2080-\u209C\u2100-\u214F\U0001D49C-\U0001D7FF'!?]*(?:\.[A-Za-z_\u00C0-\u024F\u0370-\u03FF\u2100-\u214F\U0001D49C-\U0001D7FF][\w\u00C0-\u024F\u0370-\u03FF\u2080-\u209C\u2100-\u214F\U0001D49C-\U0001D7FF'!?]*)*")


def strip_prefix(line):
    """Return (keyword, rest) if line starts a declaration, else (None, None)."""
    s = line
    # attributes
    while True:
        s2 = s.lstrip()
        if s2.startswith("@["):
            depth = 0
            for i, ch in enumerate(s2):
                if ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        s = s2[i + 1:]
                        break
            else:
                return None, None
            continue
        break
    toks = s.split()
    i = 0
    while i < len(toks) and toks[i] in MODS:
        i += 1
    if i < len(toks) and toks[i] in KW:
        return toks[i], " ".join(toks[i + 1:])
    return None, None


def build(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    n = len(lines)
    scopes = []  # dicts: kind, name, opens(list), vars(list of (line, text))
    decls = []
    pending_in = []  # 'open X in' / 'variable .. in' prefixes for next decl
    pending_open = []
    i = 0

    def cur_ns():
        parts = []
        for s in scopes:
            if s["kind"] == "namespace":
                parts += s["name"].split(".")
        return parts

    def cur_opens():
        o = []
        for s in scopes:
            o += s["opens"]
        return o

    def cur_vars():
        v = []
        for s in scopes:
            v += s["vars"]
        return v

    def cur_opts():
        d = {}
        for s in scopes:
            d.update(s["opts"])
        return d

    root = {"kind": "root", "name": "", "opens": [], "vars": [], "opts": {}}
    scopes.append(root)
    while i < n:
        line = lines[i]
        if not line.strip() or line[0] in " \t":
            i += 1
            continue
        s = line.strip()
        # block end
        j = i + 1
        while j < n and (not lines[j].strip() or lines[j][0] in " \t" or lines[j].lstrip().startswith(CONT) and lines[j][0] in "|)}⟩]"):
            j += 1
        # trim trailing blanks
        e = j
        while e > i + 1 and not lines[e - 1].strip():
            e -= 1
        text = "\n".join(lines[i:e])
        first = s.split()[0]
        if first == "namespace":
            scopes.append({"kind": "namespace", "name": s.split()[1], "opens": [], "vars": [], "opts": {}})
        elif first == "section" or s.startswith("noncomputable section") or s.startswith("public section"):
            nm = s.split()[-1] if (first == "section" and len(s.split()) > 1) else ""
            scopes.append({"kind": "section", "name": nm, "opens": [], "vars": [], "opts": {}})
        elif first == "end":
            if len(scopes) > 1:
                scopes.pop()
        elif first == "new_file":
            pass
        elif first == "set_option" and not s.endswith(" in"):
            t = s.split()
            if len(t) >= 3:
                scopes[-1]["opts"][t[1]] = t[2]
        elif first == "open" and not s.startswith("open private"):
            body = s[4:].strip()
            is_in = body.endswith(" in")
            if is_in:
                body = body[:-3].strip()
            if body.startswith("scoped"):
                body = body[6:].strip()
            names = []
            # handle `A (x y)`, `A hiding x`, `A renaming ..`
            body = re.sub(r"\([^)]*\)", " ", body)
            body = re.split(r"\bhiding\b|\brenaming\b", body)[0]
            for t in body.split():
                if IDENT.fullmatch(t):
                    names.append(t)
            # opens are resolved relative to current namespaces as well
            if is_in:
                pending_open += names
                pending_in.append((i, text))
            else:
                scopes[-1]["opens"] += names
        elif first == "variable":
            if s.endswith(" in") or text.rstrip().endswith(" in"):
                pending_in.append((i, text))
            else:
                scopes[-1]["vars"].append((i + 1, text))
        elif first == "set_option" and s.endswith(" in"):
            pending_in.append((i, text))
        elif first in ("attribute", "universe", "import", "elab", "macro", "notation", "local", "scoped", "deriving", "mutual", "initialize_simps_projections", "infixl", "infixr", "infix", "prefix", "postfix", "syntax") and strip_prefix(line)[0] is None:
            # keep notations for reference
            if first in ("local", "scoped", "notation") or "notation" in s.split()[:4]:
                scopes[-1].setdefault("notes", []).append((i + 1, text))
        else:
            kw, rest = strip_prefix(line)
            if kw is None:
                # maybe attribute line alone followed by decl on next line
                if s.startswith("@[") and j < n:
                    pending_in.append((i, text))
                i = j
                continue
            ns = cur_ns()
            name = None
            m = IDENT.match(rest) if rest else None
            if kw == "instance":
                # instance (priority := high) name? : ...
                r = re.sub(r"^\(priority\s*:=\s*[^)]*\)\s*", "", rest or "")
                m = IDENT.match(r)
                if m and not r.startswith(":") and m.group(0) not in ("instance",):
                    name = m.group(0)
                    # an instance like `instance : Foo` has no name
                    after = r[m.end():].lstrip()
                    if r.lstrip().startswith(":"):
                        name = None
                else:
                    name = None
            elif m:
                name = m.group(0)
            if name is None:
                full = ".".join(ns + ["_inst_L%d" % (i + 1)])
            elif name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = ".".join(ns + [name])
            start = pending_in[0][0] if pending_in else i
            pre = "\n".join(t for _, t in pending_in)
            d = {"name": full, "kind": kw, "start": start + 1, "end": e, "ns": ns,
                 "opens": cur_opens() + pending_open, "vars": cur_vars(),
                 "opts": cur_opts(), "text": (pre + "\n" if pre else "") + text, "fields": []}
            if kw in ("structure", "class"):
                for bl in text.split("\n")[1:]:
                    fm = re.match(r"^  (?:\(|\[)?([A-Za-z_][\w']*)", bl)
                    if fm and not bl.startswith("   "):
                        d["fields"].append(fm.group(1))
                # single-line `where` fields are on following lines; also `mk ::`
            if kw == "inductive":
                for bl in text.split("\n")[1:]:
                    fm = re.match(r"^\s*\|\s*([A-Za-z_][\w']*)", bl)
                    if fm:
                        d["fields"].append(fm.group(1))
            decls.append(d)
            pending_in = []
            pending_open = []
        i = j
    return lines, decls


def make_index(decls):
    by = {}
    for d in decls:
        by.setdefault(d["name"], d)
        for f in d["fields"]:
            by.setdefault(d["name"] + "." + f, d)
    base = collections.defaultdict(list)
    for d in decls:
        base[d["name"].split(".")[-1]].append(d["name"])
    return by, base


def resolve(tok, d, by):
    """Resolve identifier token in the context of decl d. Returns full name or None."""
    if tok.startswith("_root_."):
        t = tok[7:]
        parts = t.split(".")
        for k in range(len(parts), 0, -1):
            c = ".".join(parts[:k])
            if c in by:
                return by[c]["name"]
        return None
    parts = tok.split(".")
    ns = list(d["ns"])
    own = d["name"].split(".")[:-1]
    prefixes = []
    for base in (own, ns):
        for k in range(len(base), -1, -1):
            p = base[:k]
            if p not in prefixes:
                prefixes.append(p)
    opens = d["opens"]
    for k in range(len(parts), 0, -1):
        head = parts[:k]
        for p in prefixes:
            c = ".".join(p + head)
            if c in by:
                return by[c]["name"]
        for o in opens:
            op = o.split(".")
            for p in prefixes:
                c = ".".join(p + op + head)
                if c in by:
                    return by[c]["name"]
    return None


def deps_of(d, by, base):
    text = d["text"]
    # drop string literals
    text = re.sub(r'"[^"\n]*"', '""', text)
    toks = set(IDENT.findall(text))
    out = set()
    unresolved_fields = set()
    for t in toks:
        r = resolve(t, d, by)
        if r and r != d["name"]:
            out.add(r)
        elif "." in t and not r:
            unresolved_fields.add(t)
    # variables in scope whose bound names appear in the text contribute their types
    var_types = set()
    for _, vt in d["vars"]:
        names = set(re.findall(r"[\(\{\[⦃]\s*((?:[A-Za-z_][\w']*\s+)*[A-Za-z_][\w']*)\s*:", vt))
        bound = set()
        for grp in names:
            bound |= set(grp.split())
        used = any(re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(b), text) for b in bound)
        vtoks = set(IDENT.findall(vt))
        for t in vtoks:
            r = resolve(t, d, by)
            if r:
                var_types.add(r)
                if used:
                    out.add(r)
    # generalized field notation: x.f where x is a local; try T.f for known types T
    cand_types = set(out) | var_types
    for t in unresolved_fields:
        segs = t.split(".")
        for k in range(1, len(segs)):
            f = segs[k]
            hit = False
            for T in list(cand_types):
                c = T + "." + f
                if c in by:
                    out.add(by[c]["name"])
                    cand_types.add(by[c]["name"])
                    hit = True
            if not hit:
                continue
    out.discard(d["name"])
    return out


def closure(roots, by, base, stop_kinds=()):
    seen = {}
    order = []
    stack = list(roots)
    while stack:
        nm = stack.pop()
        if nm in seen or nm not in by:
            continue
        d = by[nm]
        nm = d["name"]
        if nm in seen:
            continue
        ds = deps_of(d, by, base)
        seen[nm] = ds
        order.append(nm)
        if d["kind"] in ("theorem", "lemma"):
            # only the statement matters; still follow (statement text only would be better)
            pass
        for x in ds:
            if x not in seen:
                stack.append(x)
    return seen, order


if __name__ == "__main__":
    path = sys.argv[1]
    lines, decls = build(path)
    by, base = make_index(decls)
    pickle.dump((lines, decls), open(sys.argv[2], "wb"))
    kinds = collections.Counter(d["kind"] for d in decls)
    print(len(decls), "declarations", dict(kinds))
