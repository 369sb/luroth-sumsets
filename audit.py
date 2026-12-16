"""Cross-check by full Cartesian products of fixed-length digit words."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

def check(ok, why):
    if not ok:
        raise ValueError(why)

def cylinders(m, depth):
    for word in product(range(2,m+1), repeat=depth):
        a,b=0,1
        for d in word:
            q=d*(d-1)
            a,b=q*a+d-1,q*b
        yield word,Q(a,b),Q(1,b)

def audit(r,x,y,i,j):
    hits=[]
    for (u,a,b),(v,c,d) in product(cylinders(3,i),cylinders(4,j)):
        l=a+r*c+b*Q(2,5)+r*d*Q(3,11)
        h=a+r*c+b+r*d
        if l<=y and h>=x:
            hits.append((u,v,a+r*c,b,r*d))
    print(i,j,2**i*3**j,len(hits),hits[:3])
    return hits

R=Q(3,2)
U=Q(548,431)
T=Q(7405,10344)
p=audit(1,T-Q(1,1000),T+Q(1,1000),2,2)
h=audit(R,U-Q(1,10000),U+Q(1,10000),4,3)
g=audit(R,U-Q(30,10**6),U-Q(29,10**6),6,5)
check(p==[((3,3),(4,2),Q(49,72),Q(1,36),Q(1,24))],"prefix")
check(h==[((2,3,3,3),(3,4,3),Q(137,108),Q(1,432),Q(1,288))],"return")
check(not g,"forbidden gap")
check(h[0][2]/(1-h[0][3])==U and p[0][2]+p[0][3]*U==T,"endpoints")
tex=Path(__file__).with_name("main.tex").read_text()
rows={}
for i,r,a,b in re.findall(r"(?m)^(\d+)&\$([\d/]+)\$&(\d+)&(\d+)&",tex):
    rows[int(i)]=(Q(r),Q(a)/168,Q(b)/168)
check(set(rows)==set(range(1,29)),"table")
for i,(r,a,b) in rows.items():
    pieces=[]
    for (v,l,u) in rows.values():
        for d in (2,3,4):
            q=d*(d-1)
            if v*q==r:
                pieces.append((l+r/d,u+r/d))
            if d<4 and r*q==v:
                pieces.append(((l+d-1)/q,(u+d-1)/q))
    cuts=sorted({a,b}|{z for pair in pieces for z in pair if a<z<b})
    for x,y in zip(cuts,cuts[1:]):
        check(any(l<=x and y<=u for l,u in pieces), (i,x,y))
check(rows[11][0]==1 and rows[11][1]<=Q(49,72)+Q(5,72) and rows[11][2]==2,"join")
check(rows[17][0]==R and rows[17][1]<=Q(137,108)+Q(5,864) and rows[17][2]==Q(5,2),"return join")
print("Verified the manuscript table without using its suggested chains.")

def affine(word):
    a,b=0,1
    for d in word:
        a,b=d*(d-1)*a+(d-1),d*(d-1)*b
    return a,b
check(affine((2,3,3,3))==(302,432),"A periodic map")
check(affine((3,4,3))==(164,432),"B periodic map")
def prepend(w,x):
    a,b=affine(w)
    return (a+x)/b
x,y=Q(302,431),Q(164,431)
check(x+R*y==U and prepend((2,3,3,3),x)==x and prepend((3,4,3),y)==y,"U coordinates")
a,b=prepend((3,3),x),prepend((4,2),y)
check((a,b)==(Q(176,431),Q(3181,10344)) and a+b==T,"T coordinates")
print("Both unique endpoint decompositions verified.")
