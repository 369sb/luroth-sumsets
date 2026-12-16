"""Concrete audit of the hypotheses of Steps.lean, separate from the Lean proof."""
from decompose import F,rows,decompose,T,U,R

def val(n,p):
    if n<=0:
        raise ValueError(n)
    k=0
    while n%p==0:
        n//=p
        k+=1
    return k

def state(idx,z,L):
    r=rows[idx][0]
    i=max(0,val(z.denominator,2)-3)
    j=max(0,val(z.denominator,3)-1)
    u=4+val(r.numerator,2)-val(r.denominator,2)
    v=2+val(r.numerator,3)-val(r.denominator,3)
    delta=1+r-z
    h=0 if delta==0 else (7//delta).bit_length()-1
    if not (0<=u<=6 and 0<=v<=4 and 0<=h<=L):
        raise ValueError('Valid',idx,z)
    rank=2*i+u+((2*j+v)*(2*L+2)+2*h if j else 0)
    return i,j,u,v,h,rank

def test(target,r):
    trace=[]
    decompose(target,r,trace=trace)
    q=target.denominator
    a,b=val(q,2),val(q,3)
    m=q//(2**a*3**b)
    L=(336*q).bit_length()-1
    seen=set()
    n=0
    for idx,z,e,dst,new in trace:
        i,j,u,v,h,f=state(idx,z,L)
        I,J,V,W,H,g=state(dst,new,L)
        if i+j:
            if seen or not g<f:
                raise ValueError('rank',target,z)
            if e[0]=='A':
                ok=(I==max(i-1,0) and V==u+1 and
                    ((e[1]=='2' and J==j and W==v and H+1==h) or
                     (e[1]=='3' and J==max(j-1,0) and W==v+1)))
            else:
                ok=(I==i and J==j and
                    ((e[1]=='2' and V+1==u and W==v and H==h) or
                     (e[1] in '34' and V<u and W+1==v)))
            if not ok:
                raise ValueError('step',target,e)
            n+=1
        else:
            w=24*m*z
            key=idx-1,w
            if w.denominator!=1 or not (0<=w<=168*m and 1<=idx<=28) or key in seen:
                raise ValueError('grid',target,z)
            seen.add(key)
    if n>(2*b+4)*(2*L+2)+2*a+6+2*L or len(seen)>28*(168*m+1):
        raise ValueError('length',target)
    return n,len(seen)

if __name__=='__main__':
    cases=set()
    for r,left in [(F(1),T),(R,U)]:
        for d in range(1,51):
            cases.update((F(p,d),r) for p in range(-(-left*d//1),int((1+r)*d)+1))
        for d in (2**1000,3**100,6**100,2**125*3**25*5,2**5*3**7*11,625):
            cases.update(((1 if r==1 else 2)+F(sign,d),r) for sign in (-1,1))
    lengths=[test(t,r) for t,r in cases]
    print('targets',len(cases),'active steps',sum(n for n,g in lengths),'grid steps',sum(g for n,g in lengths))
