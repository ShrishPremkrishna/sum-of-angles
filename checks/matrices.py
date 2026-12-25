"""The matrix conditions of Lemma 4.5 of the paper for d = 25, ..., 75, in exact arithmetic.
An independent check: the Lean proof does not need it.

    python3 matrices.py rows.txt

Every number is an interval with rational ends, so nothing is rounded without control. Only pi and one
logarithm are not rational; they are enclosed by partial sums of their series. The standard library is enough.
"""
from fractions import Fraction as Q
import sys

BITS = 260                                      # ends are rounded outwards to multiples of 2^-260


def down(x): return Q((x.numerator << BITS)//x.denominator, 1 << BITS)
def up(x): return -down(-x)


class I:
    def __init__(s, lo, hi=None): s.lo, s.hi = down(Q(lo)), up(Q(lo if hi is None else hi))
    def __add__(s, o): o = wrap(o); return I(s.lo+o.lo, s.hi+o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s+(-wrap(o))
    def __rsub__(s, o): return wrap(o)-s
    def __mul__(s, o):
        ends = [s.lo*o, s.hi*o] if not isinstance(o, I) else [x*y for x in (s.lo, s.hi) for y in (o.lo, o.hi)]
        return I(min(ends), max(ends))
    __rmul__ = __mul__
    def __truediv__(s, o):
        if not isinstance(o, I): return s*(1/Q(o))          # an exact factor is not rounded first
        assert o.lo > 0 or o.hi < 0
        return s*I(1/o.hi, 1/o.lo)
    def __rtruediv__(s, o): return wrap(o)/s


def wrap(x): return x if isinstance(x, I) else I(x)


def alternating(term, last):
    """The sum of (-1)^j term(j). The terms are positive and decrease from the last two on, so two partial sums enclose it."""
    s = I(0)
    for j in range(last+1):
        old, s = s, s+(term(j) if j % 2 == 0 else -term(j))
    return I(min(old.lo, s.lo), max(old.hi, s.hi))


arctan = lambda k, last: alternating(lambda j: I(Q(1, (2*j+1)*k**(2*j+1))), last)     # of 1/k
pi = 16*arctan(5, 60)-4*arctan(239, 20)
pi2 = pi*pi


def log(p):
    """Rational p > 1. log p = m log 2 + 2 artanh z with p = 2^m (1+z)/(1-z), 0 <= z <= 1/3."""
    def artanh(z, n=90):
        s = sum((I(z**(2*j+1)/(2*j+1)) for j in range(n)), I(0))
        return I(s.lo, s.hi+z**(2*n+1)/((2*n+1)*(1-z*z)))
    m = 0
    while p/2**m >= 2: m += 1
    q = p/2**m
    return 2*m*artanh(Q(1, 3))+2*artanh((q-1)/(q+1))


def grams(dl):
    """N_p and N_q: half the integrals over [0,1] of p_i' p_j' and q_i' q_j'. See the proof of Lemma 4.5.
    x = b-1/2, w = c^2-x^2 = b(1-b)+eps, c = 1/2+dl, eps = dl(1+dl); sigma = dl(1-eps/w)."""
    c, eps = Q(1, 2)+dl, dl*(1+dl)
    M = [log((1+dl)/dl)/c]                      # M[j] = integral of x^(2j)/w
    for j in range(1, 64): M.append(c*c*M[-1]-Q(1, (2*j-1)*4**(j-1)))
    P = [None, M[0]]                            # P[m] = integral of w^-m
    for m in range(1, 4): P.append(I(1/eps**m)/(2*m*c*c)+Q(2*m-1)/(2*m*c*c)*P[m])
    fac, pw = [1], [I(1)]
    for j in range(1, 140): fac.append(fac[-1]*j); pw.append(pw[-1]*pi)
    cosine = alternating(lambda j: pw[2*j]/fac[2*j]*M[j], 50)                          # of cos(pi x)/w
    sine = lambda k: alternating(lambda j: pw[2*j+1]*k**(2*j+1)/fac[2*j+1]*M[j+1], 60)   # of x sin(k pi x)/w
    s1 = dl*(2/pi-eps*cosine)                   # of sin(pi b) sigma
    c1 = 2*dl*(2/pi2-eps*sine(1))               # of cos(pi b) p3
    c3 = 2*dl*(2/(9*pi2)+eps*sine(3))           # of cos(3 pi b) p3
    s0 = dl*(1-eps*M[0])                        # of sigma
    ss = 4*dl**2*eps**2*(c*c*P[4]-P[3])         # of sigma'^2
    pp = 4*dl**2*(1+2*eps*P[1]+(eps**2-4*eps*c*c)*P[2]-4*eps**2*c*c*P[3]+4*eps**2*c**4*P[4])   # of p3'^2
    a, g = pi2/4*c1, (9*pi2*c3-pi2*c1)/2
    return ([[pi2/16-Q(1, 2), -pi2/8, a], [-pi2/8, pi2*Q(5, 2), g], [a, g, pp/2]],
            [[I(Q(1, 6)), 2/pi, s0], [2/pi, pi2/4, pi2/2*s1], [s0, pi2/2*s1, ss/2]])


def det(M):
    if len(M) == 1: return wrap(M[0][0])
    return sum(((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M))), I(0))


def inverse(N):
    n, D = range(len(N)), det(N)
    minor = lambda i, j: [[N[x][y] for y in n if y != j] for x in n if x != i]
    return [[(-1)**(i+j)*det(minor(j, i))/D for j in n] for i in n]


def least_minor(M):
    """The smallest lower bound of a leading minor. The matrix is positive definite if it is positive."""
    M = [[wrap(x) for x in r] for r in M]
    return min(det([r[:k] for r in M[:k]]).lo for k in range(1, len(M)+1))


T = range(3)
def square(f): return [[f(i, j) for j in T] for i in T]
def symmetric(u): return [[u[0], u[1], u[2]], [u[1], u[3], u[4]], [u[2], u[4], u[5]]]
def beta(f, g): return 2*f*(1+f)+f*(f+g)/2
def A_plus_X(f, g): return f*f/4-f*g-g*g/4-beta(f, g)      # A + X11


def read(name):
    """For each row everything that a mixture mixes: f, g, A, a, X without X11, R, and sum omega k, sum omega k k^T for W."""
    rows, dl = {}, set()
    for line in open(name):
        if line.startswith('#'): continue
        d, f, delta, a, *z = map(Q, line.split())
        X, R, count, w = symmetric(z[:6]), symmetric(z[6:12]), int(z[12]), z[13:]
        g = 2*f/(d-2)
        k, om = [w[4*i:4*i+3] for i in range(count)], [w[4*i+3] for i in range(count-1)]
        om.append(1-g-sum(om))
        assert len(w) == 4*count-1 and min(om) > 0 and 0 < delta < 1
        A = A_plus_X(f, g)-X[0][0]
        X[0][0] = Q(0)
        rows[int(d)] = dict(f=f, g=g, A=A, a=a, X=X, R=R, k=[sum(o*v[i] for o, v in zip(om, k)) for i in T],
                            kk=square(lambda i, j: sum(o*v[i]*v[j] for o, v in zip(om, k))))
        dl.add(delta)
    assert len(dl) == 1
    return rows, dl.pop()


def mix(x, y, s): return [mix(u, v, s) for u, v in zip(x, y)] if isinstance(x, list) else (1-s)*x+s*y


def conditions(p, d, Np, Nq):
    """Np and Nq are the inverse matrices."""
    f, g, a, R, n = p['f'], p['g'], p['a'], p['R'], d-1
    assert (n-1)*g == 2*f and f > 0 and 0 < g < 1 and 0 <= a <= 1+f
    at = lambda i, j, k: int(i == j == k)
    mu, X = (3*f+g)/2, [r[:] for r in p['X']]
    X[0][0] = A_plus_X(f, g)-p['A']
    v = [p['k'][i]-(mu if i == 0 else 0) for i in T]
    return dict(
        MR=square(lambda i, j: R[i][j]+a*Nq[i][j]),
        M1=square(lambda i, j: (1+f-a)*Nq[i][j]-R[i][j]-at(i, j, 1)*f/2),
        M0=square(lambda i, j: (1+f)/n*Np[i][j]-(1-Q(1, n))*X[i][j]-at(i, j, 0)*beta(f, g)),
        M2=[[g, *v]]+[[v[i]]+[(1+f)*Np[i][j]+X[i][j]-p['kk'][i][j]+at(i, j, 0)*mu**2 for j in T] for i in T])


if __name__ == '__main__':
    rows, dl = read(sys.argv[1])
    low, top = rows[24], rows[75]
    Np, Nq = grams(dl)
    for name, N in (('N_p', Np), ('N_q', Nq)):
        print(name, [f'{float(N[i][j].lo):.9f}' for i in T for j in T if i <= j])
        assert least_minor(N) > 0
    print('widest entry: %.0e' % max(float(x.hi-x.lo) for N in (Np, Nq) for r in N for x in r))
    Np, Nq = inverse(Np), inverse(Nq)
    good = True
    for d in range(25, 76):
        h = lambda p: 2*p['f']-(d-2)*p['g']
        s = h(low)/(h(low)-h(top))              # h is affine and vanishes for the mixture
        assert 0 <= s <= 1
        least = {k: least_minor(M) for k, M in conditions({k: mix(low[k], top[k], s) for k in low}, d, Np, Nq).items()}
        good &= min(least.values()) > 0
        print(f'd = {d}  s = {float(s):.6f}  least leading minors:', '  '.join(f'{k} {float(v):.2g}' for k, v in least.items()))
    print('All matrices are positive definite.' if good else 'FAILED')
    sys.exit(not good)
