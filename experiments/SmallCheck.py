"""Rational interval checks of the numerical substitutions in SharpSmall.md
and SquareRootEqualityFive.md. These do not check the geometric arguments."""
from fractions import Fraction as F
from math import isqrt

class Box:
    def __init__(self,l,u=None):
        self.l,self.u = F(l),F(l if u is None else u)
        assert self.l <= self.u
    def __add__(self,x):
        y = box(x)
        return Box(self.l+y.l,self.u+y.u)
    __radd__ = __add__
    def __neg__(self):
        return Box(-self.u,-self.l)
    def __sub__(self,x):
        return self + (-box(x))
    def __rsub__(self,x):
        return box(x) - self
    def __mul__(self,x):
        y = box(x)
        v = [a*b for a in (self.l,self.u) for b in (y.l,y.u)]
        return Box(min(v),max(v))
    __rmul__ = __mul__
    def __truediv__(self,x):
        y = box(x)
        assert y.l*y.u > 0
        return self * Box(1/y.u,1/y.l)
    def __rtruediv__(self,x):
        return box(x)/self
    def __pow__(self,n):
        assert n == 2
        return self*self
    def __lt__(self,x):
        return self.u < box(x).l
    def __gt__(self,x):
        return self.l > box(x).u
    def __repr__(self):
        return f"[{float(self.l):.10f}, {float(self.u):.10f}]"

def box(x):
    return x if isinstance(x,Box) else Box(x)

def root(k):
    m = 10**18
    r = isqrt(k*m*m)
    assert r*r <= k*m*m < (r+1)**2
    return Box(F(r,m),F(r+1,m))

def seven(k,term):
    s = root(k)
    return -54*(k-1)+20*s+term+F(4,25)*(44*s-54)-16

def test_seven():
    z = [4,2,-1,-3,-3,-1,2]
    assert sum(z)==0
    assert [sum(z[i]*z[(i+j)%7] for i in range(7)) for j in range(4)] == [44,27,-10,-39]
    assert seven(7,39*7)<0 and (20+F(176,25))/(2*root(7))<15
    assert seven(5,F(78*16,7))<0 and seven(6,F(78*20,7))<0
    H = [2,3,3,3,2,2,2]
    assert [H[i]+H[i-3] for i in range(7)] == [4,5,5,5,5,5,5]
    term = -2*sum(H[i]*z[i]*z[(i+3)%7] for i in range(7))
    assert term==178 and seven(5,term)<0

def test_eight():
    s = root(8)
    for n,o in [(129,24),(130,23)]:
        q,r = F(56,n),(8-s)/n
        U = 4*q*(8+s)-14
        assert 14*r*o*o > U*(s*o-2) and 28*r*o > U*s
    n,o = 129,23
    q,r = F(56,n),(8-s)/n
    U = 4*q*(8+s)-14
    assert s*o-2-(4*q*q/U-r)*o*o < F(124,100)
    assert F(146,100) < r*o-2*q*o/U*(2*q-1) < F(148,100)
    assert 100*F(46,100)**2 > (8+s)*F(124,100)

def cells(k,d,w=0,p=0,u=0,v=0):
    a,b,t = {5:(-11,-4,1),6:(-27,-9,2),7:(-16,-5,1)}[k]
    s = root(k)
    r = (k-s)/(2*k*k+d)
    z,l,m = 2*(k-1),2*(k-1)**2-2*w,2*k-2+d+w
    h = (k-2)*w-2*p-u
    rows = [(z,z*a-2*w*t,a-t),(l,l*b+t*(k*m-2*v-h-u),b+t),
            (w,2*w*b+t*(h-2*p),2*b+(k-3)*t),(m,t*(2*v-h),-t)]
    af2 = 2*(a+(k-1)*b)**2 + sum((2*j+t)*S-count*j*(j+t) for count,S,j in rows)
    fAf = 2*a*a+2*z*a*b-4*w*b*t+2*(p-h+v)*t*t
    return k*s*(2*a*a+z*b*b+(w+m)*t*t)-(k-s)*fAf-af2+2*k*r*(2*a+z*b+(m-w)*t)**2

def test_cells():
    data = {5:([10719],[4127,4800,1500,1300]),6:([51030,31700,13900,-2400],[17040,20500,6800,6800]),
            7:([21000,14310,8100,2200],[4240,5400,1870,2000])}
    for k,(bounds,losses) in data.items():
        for d,cap in enumerate(bounds, int(k!=5)):
            f = cells(k,d)
            assert f<F(cap,100), (k,d,f)
            for i,loss in enumerate(losses):
                delta = f-cells(k,d,*[int(j==i) for j in range(4)])
                assert delta>F(loss,100), (k,d,i,delta)

def test_six():
    g,j = [-1,-2,-1,1,1],[6,6,6,4,4]
    s,q,r = root(6), F(30,73),(6-root(6))/73
    E = q*(6+s)
    b = 0
    for i in range(5):
        for t in range(5):
            dist = min(abs(i-t),5-abs(i-t))
            M = r + s*(dist==0) - (dist==1)
            D = E - [0,5,s+1+({i,t}=={0,2})][dist]
            b += g[i]*g[t]*M+2*g[i]*j[t]*(q-(dist==2))+j[i]*j[t]*D
    assert b < F(-27,100), b

def test_rayleigh():
    s5 = root(5)
    a = (s5-1)/2
    for k,d,U,V,P,m,Q,low in [(6,1,11,5,42,74,17,24),(7,2,20,8,60,130,27,159)]:
        s,r = root(k),(k-root(k))/(2*k*k+d)
        assert 2*V*a>s
        f = 5*(a-s)*U*U+10*(k-2)*U*V-5*s*(k-2)*V*V+(2*V*a-s)*P+a*m-s5*Q-144*r
        assert f>low, f
    B = 15*(s5-3/(s5-a))
    r = (5-s5)/50
    for j,(g,low) in enumerate(zip([1,1,F(3,2),2,2+a,2+a],[927,866,843,919,1267,1863])):
        P = 30-j
        q = (a*a*(P+(2+a)*g*j)**2/B-s5*(P+g*g*j)+3*a*(P-j)/2-6*g*j
             -r*(2+a-g)**2*min(j,5-j)**2)/s5
        assert q>F(low,100), (j,q)
        assert low//100+1 > F(15+j,2), (j,q)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for fn in [test_seven,test_eight,test_cells,test_six,test_rayleigh]:
        fn()
        print(fn.__name__, "passed")
