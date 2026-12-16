"""Cross-check the printed data independently of the square-edge lookup."""
from pathlib import Path
import re
from fractions import Fraction as F
from decompose import decompose, R, rows, D
from periods import shortest, require

text=Path(__file__).with_name('main.tex').read_text(encoding='ascii')
table=re.findall(r'(?m)^(\d+) & (\d+) & (\d+) & (\d+) & (\d+)\\\\',text)
require(len(table)==10)
for line in table:
    n,q,m,s,t=map(int,line)
    require(q==5**n and shortest(q)==(m,s,t))
    require(max(s,t)==m and pow(2,s,q)*pow(6,t,q)%q==1)
    a=1
    for i in range(m):
        v=a
        for j in range(m):
            if i+j>0:
                require(v!=1)
            v=6*v%q
        a=2*a%q
print('All 10 printed minima verified by exhaustive smaller squares.')
require(D==24 and sum(h-l for _,l,h,_ in rows.values())==F(148,7))
require(all(48%v.denominator==0 for v,_,_,_ in rows.values()))
require(tuple(map(lambda w:len(w[1]),decompose(F(3126,3125))[2:]))==(524,490))
n=0
for a,b,m in [(1000,0,1),(0,100,1),(100,100,1),(125,25,5),(5,7,11),(0,0,625)]:
    q=2**a*3**b*m
    for r in (1,R):
        for base in ([1] if r==1 else [2]):
            for sign in (-1,1):
                target=base+F(sign,q)
                x,y,u,v=decompose(target,r)
                require(2*max(len(u[0]),len(v[0]))+1>=a)
                if m>1:
                    require(max(len(u[1]),len(v[1]))>=shortest(m)[0])
                n+=1
print(n,'extra denominator tests passed, including 2^1000 and 3^100.')
