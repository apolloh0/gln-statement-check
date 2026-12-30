# numeric check of the operators exactly as written in the statement (finite differences)
import cmath, math
H = 1e-3
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def onep(i,j,x):
    M=[[1,0],[0,1]]; M=[[complex(v) for v in r] for r in M]; M[i][j]+=x; return M
def det(g): return g[0][0]*g[1][1]-g[0][1]*g[1][0]
def deriv(F):  # d/dt F(t) at 0
    return (F(H)-F(-H))/(2*H)
def lie(mult, i, j, psi, sign=+1):
    # sign=+1: sigma ; sign=-1: conj sigma (direction sigma-bar I = -direction sigma I in sigma-coordinate)
    def out(g):
        d1 = deriv(lambda t: psi(mul(g, onep(i,j,t))))
        if mult==1: return d1
        dI = deriv(lambda t: psi(mul(g, onep(i,j,sign*1j*t))))
        return (d1 - 1j*dI)/mult
    return out
def casimir(mult, phi, g, sign=+1):
    return sum(lie(mult,i,j,lie(mult,j,i,phi,sign),sign)(g) for i in range(2) for j in range(2))
def centre(mult, phi, g, sign=+1):
    return sum(lie(mult,i,i,phi,sign)(g) for i in range(2))
g=[[1.5,0.3],[0.2,1.7]]
print("REAL PLACE")
for w in (0.5, 0.8, 1.0):
    f=lambda h,w=w: (abs(det(h))/(abs(h[1][0])**2+abs(h[1][1])**2))**w   # y^w, weight 0
    print(" y^w, w=%.1f: C f/f = %.6f  (2w(w-1) = %.6f)   Zf = %.1e"%(w,(casimir(1,f,g)/f(g)).real,2*w*(w-1),abs(centre(1,f,g))))
for k in (1,2,3):
    def fk(h,k=k):
        z=(h[0][0]*1j+h[0][1])/(h[1][0]*1j+h[1][1])
        return cmath.exp(2j*math.pi*z)*det(h)**(k/2)/(h[1][0]*1j+h[1][1])**k
    r=casimir(1,fk,g)/fk(g)
    print(" holomorphic weight %d: C f/f = %.6f%+.6fi  (k(k-2)/2 = %.2f)  Zf/f=%.1e"%(k,r.real,r.imag,k*(k-2)/2,abs(centre(1,fk,g)/fk(g))))
print("COMPLEX PLACE (mult=2)")
gc=[[1.5+0.2j,0.3-0.4j],[0.2+0.1j,1.7-0.3j]]
for w in (1.0, 1.4, 2.0):
    f=lambda h,w=w: (abs(det(h))/(abs(h[1][0])**2+abs(h[1][1])**2))**w   # y^w on H^3, spherical
    for sign,name in ((+1,'sigma'),(-1,'conj sigma')):
        r=casimir(2,f,gc,sign)/f(gc)
        print(" y^w, w=%.1f, %-10s: C f/f = %.5f%+.5fi  (w(w-2)/2 = %.5f)  Zf=%.1e"%(w,name,r.real,r.imag,w*(w-2)/2,abs(centre(2,f,gc,sign))))
# a non-trivial character of C^x: chi1 = (z/|z|)^m, chi2 = (z/|z|)^-m ; test vector not K-finite needed: use
# f(g) = y^w * ((conj(c)*?)) -- use highest K-type-free test: function F(g) = (d/|d|)^{-m}... on the big cell instead:
for m in (1,2):
    def f(h,m=m):
        # element of Ind(chi1,chi2), chi1(z)=(z/|z|)^m, chi2=chi1^{-1}: f(n diag(a,d) x) = chi1(a)chi2(d)|a/d|_C^{1/2} f(x);
        # defined on big cell via lower-right entries: f(h) = (det/|det|)^m * (d/|d|)^{-2m} * |det|/|d|^2 * B(c/d), B bump -> take B smooth
        c,d_=h[1][0],h[1][1]; D=det(h)
        u=c/d_
        return (D/abs(D))**m*(d_/abs(d_))**(-2*m)*abs(D)/abs(d_)**2*cmath.exp(-abs(u)**2)
    for sign,name in ((+1,'sigma'),(-1,'conj sigma')):
        r=casimir(2,f,gc,sign)/f(gc)
        print(" Ind((z/|z|)^%d,(z/|z|)^-%d), %-10s: C f/f = %.5f%+.5fi  (predicted m^2/2-1/2 = %.5f)"%(m,m,name,r.real,r.imag,m*m/2-0.5))
