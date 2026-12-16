"""Arithmetic lower bounds for periods in bounded-digit Luroth decompositions."""
from fractions import Fraction
from decompose import decompose

def shortest(q):
    """Minimum max(s,t)>0 with 2**s * 6**t = 1 modulo q, gcd(q,6)=1."""
    from math import gcd
    if q<=1 or gcd(q,6)!=1:
        raise ValueError('modulus must exceed one and be coprime to six')
    two,six={1:0},{1:0}
    a=b=c=d=1
    i2,i6=pow(2,-1,q),pow(6,-1,q)
    for k in range(1,q+1):
        a,b,c,d=a*2%q,b*6%q,c*i2%q,d*i6%q
        if c in six:
            return k,k,six[c]
        two[a]=k
        if d in two:
            return k,two[d],k
        six[b]=k
    raise ArithmeticError('unreachable')

def brute(q):
    for k in range(1,q+1):
        for i in range(k+1):
            if pow(2,i,q)*pow(6,k,q)%q==1 or pow(2,k,q)*pow(6,i,q)%q==1:
                return k

def require(ok):
    if not ok:
        raise AssertionError('arithmetic cross-check failed')

if __name__=='__main__':
    from math import gcd
    for q in range(2,501):
        if gcd(q,6)==1:
            require(shortest(q)[0]==brute(q))
    print('n q M s t constructed-period-lengths')
    for n in range(1,17):
        q=5**n
        m,s,t=shortest(q)
        require(m==max(s,t)>0 and pow(2,s,q)*pow(6,t,q)%q==1)
        if n>1:
            det=abs(old_s*t-old_t*s)
            require(det%(4*5**(n-2))==0)
            require(det==0 or 25*m*m>=4*q)
        old_s,old_t=s,t
        period='-'
        if n<=6:
            x,y,a,b=decompose(Fraction(q+1,q))
            period=(len(a[1]),len(b[1]))
            require(max(period)>=m)
        print(n,q,m,s,t,period)
