from decompose import *
cases=set()
for r,left in ((F(1),T),(R,U)):
    for d in range(1,51):
        for n in range(-(-left*d//1),int((1+r)*d)+1):
            cases.add((F(n,d),r))
    for n in (0,1,2,5,10,25,100):
        cases.add((left+F(1,1000*432**n),r))
    for t in [left,1+r,(F(121,168) if r==1 else F(107,84))]:
        cases.add((t,r))
for t,r in sorted(cases):
    decompose(t,r)
print('Verified',len(cases),'distinct (target,weight) pairs.')
