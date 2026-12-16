"""SMT audit of the finite claims, using exact linear real arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from z3 import And, Or, Not, Real, RealVal, SolverFor, unsat, get_version_string

def q(x):
    return RealVal(str(x))

checks=0
def exclude(name, *constraints):
    global checks
    s=SolverFor('QF_LRA')
    s.add(*constraints)
    status=s.check()
    if status!=unsat:
        raise RuntimeError((name,status,s.model() if str(status)=='sat' else s.reason_unknown()))
    checks+=1

def inside(x,l,h):
    return And(l<=x,x<=h)

z=Real('z')
rows=[]
for line in Path(__file__).with_name('certificate.txt').read_text().splitlines():
    i,r,l,h,*_=line.split()
    rows.append((F(r),q(l)/168,q(h)/168))
if len(rows)!=28:
    raise ValueError('certificate length')
for i,(r,l,h) in enumerate(rows,1):
    alternatives=[]
    for v,a,b in rows:
        for d in (2,3,4):
            k=d*(d-1)
            if v==k*r and d<=3:
                alternatives.append(inside(k*z-(d-1),a,b))
            if v*k==r:
                alternatives.append(inside(z-q(r)/d,a,b))
    exclude(('uncovered',i),inside(z,l,h),Not(Or(*alternatives)))

# Real tail variables are intentionally free, subject only to finite word
# constraints and the convex hull bounds. This overapproximates both sets.
def tails(prefix,m,n):
    t=[Real(prefix+str(i)) for i in range(n+1)]
    constraints=[inside(x,q(m-1)/(m*(m-1)-1),1) for x in t]
    for x,y in zip(t,t[1:]):
        constraints.append(Or(*[y==d*(d-1)*x-(d-1) for d in range(2,m+1)]))
    return t,constraints

def force(t,word):
    return And(*[y==d*(d-1)*x-(d-1) for d,x,y in zip(word,t,t[1:])])

T,U,R=q('7405/10344'),q('548/431'),q('3/2')
P=lambda t:q('49/72')+t/36
H=lambda t:q('137/108')+t/432
for r,c,w,u,v,f in [(1,T,1000,[3,3],[4,2],P),(R,U,10000,[2,3,3,3],[3,4,3],H)]:
    a,ca=tails('a',3,len(u))
    b,cb=tails('b',4,len(v))
    x=a[0]+r*b[0]
    exclude('other prefixes',*ca,*cb,inside(w*(x-c),-1,1),
            Not(And(force(a,u),force(b,v),x==f(a[-1]+R*b[-1]))))
a,ca=tails('a',3,6)
b,cb=tails('b',4,5)
exclude('gap',*ca,*cb,inside(10**6*(U-a[0]-R*b[0]),29,30))
exclude('return and join',Not(And(H(U)==U,P(U)==T,
        rows[16][1]<=H(R+1),rows[16][2]==R+1,
        rows[10][1]<=P(R+1),rows[10][2]==2)))
if rows[16][0]!=F(3,2) or rows[10][0]!=1:
    raise ValueError('seed labels')
exclude('gap propagation',inside(10000*(z-U),-1,1),
        Not(And(inside(10000*(H(z)-U),-1,1),inside(1000*(P(z)-T),-1,1))))
print('Z3',get_version_string(),checks,'counterexample queries UNSAT')
