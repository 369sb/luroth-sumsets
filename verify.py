"""Independent exact check. Run with Python 3. No external packages."""
from fractions import Fraction as F
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def branch(r, label):
    d = int(label[1])
    q = d*(d-1)
    if label in ('A2','A3'):
        return q*r, F(1,d), F(1,q)
    require(label in ('B2','B3','B4'), label)
    return r/q, r/d, F(1)

rows = {}
for line in Path(__file__).with_name('certificate.txt').read_text().splitlines():
    i,r,a,b,*chain = line.split()
    rows[i] = F(r), F(int(a),168), F(int(b),168), chain
require(len(rows)==28, 'row count')
for i,(r,a,b,chain) in rows.items():
    end = a
    require(0 < r and a < b, i)
    for entry in chain:
        label, j = entry.split('.')
        t,offset,scale = branch(r,label)
        u,l,h,_ = rows[j]
        require(t==u and offset+scale*l <= end < offset+scale*h, (i,entry))
        end = offset+scale*h
    require(end>=b, i)
require(rows['11'][:3]==(1,F(121,168),2), 'seed A')
require(rows['17'][:3]==(F(3,2),F(107,84),F(5,2)), 'seed B')

def prune(r,low,high,counts):
    pool = [(r,F(0),F(1))]
    for n in counts:
        new = []
        for t,x,y in pool:
            labels = ('A2','A3') if t<=1 else ('B2','B3','B4')
            for name in labels:
                v,b,c = branch(t,name)
                start,scale = x+y*b,y*c
                left = start+scale*(F(2,5)+v*F(3,11))
                right = start+scale*(1+v)
                if left<=high and low<=right:
                    new.append((v,start,scale))
        require(len(new)==n, (low,n,new))
        pool = new
    return pool

r = F(3,2)
U,T = F(548,431),F(7405,10344)
P = lambda x: F(49,72)+x/36
H = lambda x: F(137,108)+x/432
require(P(U)==T and H(U)==U, 'fixed point')
require(U<F(107,84)<=H(F(5,2)) and F(121,168)<=P(F(5,2)), 'overlap')
require(prune(F(1),T-F(1,1000),T+F(1,1000),[1]*4)
        ==[(r,F(49,72),F(1,36))], 'prefix')
require(prune(r,U-F(1,10000),U+F(1,10000),[2]*6+[1])
        ==[(r,F(137,108),F(1,432))], 'return')
require(not prune(r,U-F(30,10**6),U-F(29,10**6),[2]*6+[1,2,1,0]), 'gap')
print('Verified 28 covers, two isolated branches, overlap and an excluded interval.')
print('Upper component endpoints:', T, U)
