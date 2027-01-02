"""Exact checks for the registration inequality, using the pinned AIR bytes."""
from fractions import Fraction as F
from math import comb, isqrt, log2
from pathlib import Path
from struct import unpack_from
from hashlib import sha256

P, D = 2**31-1, 2**256
A = (D + P**5 - 1) // P**5
E = D - P*A
a, c = F(A,D), F(A,E)
C = 1 + F(1,2**92)
budget = F(1,2**128)


def costs(n,b,q,k,r,cols,lanes,helpers,links,degree,opens,blocks,attempts,slots):
    N, R, f = 2**(n+b), 2**n, n-4
    t = isqrt((121*R*N-1)//100)+1
    l = N*(t-R)//(t*t-N*R)
    m = 4*((t+15)//16)-1
    L = 9*n+2*cols+k*attempts+2*blocks+31+slots+6*q-3
    def ceil(x,y):
        return (x+y-1)//y
    caps = [ceil(1331*N*N,3*R)] + [ceil(1331*(N//j)**2,R//j-1) for j in (4,16)]
    sa = l*(lanes-1+n+helpers+1+n*r+opens+1+k)+2*(q-1)+1+2*f
    copy = l*(links*(degree+4))**2
    sb = copy+(cols-1)*caps[0]+14*l+sum(caps[1:])
    da = (n-1)*n*(1+r)*l + (f-1)*2*f
    db = L*copy
    j = comb(L,2)+L*(L+1)
    ood = comb(l,2)*(R*c)**k
    query = F(m,N//4)**q
    common = sa*a+sb*a*a+ood
    extra = da*a+db*a*a
    sub = common+extra+F(comb(m,q),comb(N//4,q))
    return locals()


def check(path):
    data = path.read_bytes()
    n,x,y,z,opens = unpack_from('<BHHHB',data,48)
    offset = 48+unpack_from('<I',data,16)[0]
    b,q,blocks,_,k,attempts,r = unpack_from('<BBB H BBB',data,offset)
    slots = sum(unpack_from('<HHH',data,offset+17))
    counts = unpack_from('<HHHB',data,offset+34)
    v = costs(n,b,q,k,r,x+y+z,*counts,opens,blocks,attempts,slots)
    factor = max(1,(a*P**5)**max(4,n,2*(x+y+z-1)),(c*(P**5-P))**k)
    err = factor*v['sub']+F(v['j'],D)
    upper = v['common']+v['query']
    assert upper <= budget
    assert (upper <= budget/2) == (path.name not in ("maximum","small"))
    # Integer comparison with the same common denominator as upper_le_pow2_checked.
    M = max(512,(n+b-2)*q)
    W = E**k << M
    U = ((v['sa']+v['da'])*A*(W//D) + (v['sb']+v['db'])*A*A*(W//D**2)
         + comb(v['l'],2)*(v['R']*A)**k*(1<<M)
         + v['m']**q*(W >> ((n+b-2)*q)))
    lhs = (2**92+1)*U + v['j']*(W >> 164)
    assert F(lhs,W<<92)==C*(upper+v['extra'])+F(v['j'],D)
    assert (lhs <= W>>36) == (path.name not in ('small','maximum'))
    print(path.name,sha256(data).hexdigest(),v['L'],f"{float(upper/budget):.12f}",
          f"{float(err/budget):.12f}",f"{float(F(lhs,W>>36)):.12f}",sep='\t')
    if path.name == 'maximum':
        print({key:v[key] for key in ('sa','sb','da','db','t','l','m','L','j')})
        print('exponent',log2(float(err)))
        return err


def maximum(err):
    # For fixed (n,b,q,k), every remaining term increases weakly
    # with the input counts. Each producer side has at most R rows.
    # S4 permits at most one LOGUP with two repetitions (four helpers).
    other = half = 0
    cells = 0
    for n in range(8,21,2):
        for b in range(1,29-n):
            for q in range(1,65):
                for k in range(1,5):
                    v = costs(n,b,q,k,255,255,1024,4,min(2048,4<<n),64,4,255,255,3*65535)
                    cells += 1
                    if v['query']+v['ood'] <= budget/2:
                        half = max(half,C*v['sub']+F(v['j'],D))
                    if v['query']+v['ood'] > budget:
                        continue
                    if (n,b,q,k)==(8,20,13,4):
                        assert err == max(1,(a*P**5)**508,(c*(P**5-P))**4)*v['sub']+F(v['j'],D)
                        continue
                    other = max(other,C*v['sub']+F(v['j'],D))
    print('other cells at most',float(other/budget),'units of 2^-128')
    assert other < err
    assert half < F(696377,1000000)*budget
    print(cells,'cells, exponent 129 upper bound',float(half/budget),'units of 2^-128')


if __name__=='__main__':
    base = Path(__file__).with_name('fixtures')
    for name in 'fibonacci chain payment.v1 payment.v2 preimage range_check claim allowlist'.split():
        folder = base.parents[2]/'Bytecode'/'vectors' if name.startswith('payment.') else base
        check(folder/name)
    check(base/'small')
    maximum(check(base/'maximum'))
