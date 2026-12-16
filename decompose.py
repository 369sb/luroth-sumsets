"""Exact periodic decompositions of rational inputs in the two top components."""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import argparse

T, U, R = F(7405,10344), F(548,431), F(3,2)
rows = {}
for line in Path(__file__).with_name("certificate.txt").read_text().splitlines():
    i,r,a,b,*edges=line.split()
    rows[int(i)] = F(r), F(a)/168, F(b)/168, edges
D = lcm(*[(r/int(e[1])).denominator for r,_,_,edges in rows.values()
           for e in edges if e[0]=='B'])

def affine(word, maximum):
    a,b = 0,1
    for char in word:
        d=int(char)
        if not 2<=d<=maximum:
            raise ValueError("forbidden digit")
        q=d*(d-1)
        a,b=q*a+d-1,q*b
    return a,b

def evaluate(prefix,period,maximum):
    if not period:
        raise ValueError("empty period")
    a,b=affine(prefix,maximum)
    c,d=affine(period,maximum)
    return (a+F(c,d-1))/b

def decompose(target,weight=F(1),*,trace=None):
    z,r=F(target),F(weight)
    if r not in (1,R) or not (T if r==1 else U)<=z<=1+r:
        raise ValueError("target outside the certified component")
    initial=z
    pa=pb=""
    if r==1 and z<rows[11][1]:
        pa,pb="33","42"
        z=36*z-F(49,2)
        i=17
    else:
        i=11 if r==1 else 17
    if i==17 and z==U:
        ax,by=(pa,"2333"),(pb,"343")
    else:
        while i==17 and z<rows[17][1]:
            pa+="2333"
            pb+="343"
            z=432*z-548
        seen={}
        A,B=[],[]
        while (i,z) not in seen:
            seen[i,z]=len(A),len(B)
            v,l,h,edges=rows[i]
            if not l<=z<=h or lcm(initial.denominator,D)%z.denominator:
                raise ArithmeticError("state invariant")
            if z==1+v:
                # The only possible tail coordinates are both 1.
                ax,by=(pa+''.join(A),'2'),(pb+''.join(B),'2')
                break
            for e in edges:
                d,j=int(e[1]),int(e[3:])
                w,low,high,_=rows[j]
                q=d*(d-1)
                if e[0]=='A':
                    new,vnext=q*z-(d-1),v*q
                else:
                    new,vnext=z-v/d,v/q
                if w==vnext and low<=new<=high:
                    (A if e[0]=='A' else B).append(str(d))
                    if trace is not None:
                        trace.append((i,z,e,j,new))
                    i,z=j,new
                    break
            else:
                raise ArithmeticError("no eligible transition")
        else:
            a,b=seen[i,z]
            ax=pa+''.join(A[:a]),''.join(A[a:])
            by=pb+''.join(B[:b]),''.join(B[b:])
    x,y=evaluate(*ax,3),evaluate(*by,4)
    if x+r*y!=initial:
        raise ArithmeticError("round trip")
    return x,y,ax,by

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("target",type=F,help="exact rational, e.g. 5/6")
    p.add_argument("--weighted",action="store_true",help="use x + (3/2)y")
    args=p.parse_args()
    r=R if args.weighted else F(1)
    x,y,ax,by=decompose(args.target,r)
    print(f"{args.target} = {x} + ({r}) * {y}")
    for label,(prefix,period) in zip("xy",(ax,by)):
        print(f"{label}: {prefix}({period}) repeated")

