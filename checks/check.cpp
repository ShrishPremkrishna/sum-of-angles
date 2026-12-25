// The inequality for three lines of Proposition 4.2 of the paper (the row for d = 75), by interval arithmetic.
//
//   clang++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off check.cpp -o check && ./check rows.txt 75
//
// It ends with "All charts certified." and exit status 0. This is an independent check: the Lean proof does not need
// it. Appendix A of the paper explains the charts and the zeros, README.md the error bounds. Only IEEE double arithmetic with rounding to
// nearest and a correctly rounded square root are used, and no library for sine or arctangent.
//
// A function on a box is a truncated power series in three normalized coordinates, with one bound for the sum of
// the absolute errors of all coefficients.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#ifdef __FAST_MATH__
#error Disable fast math.
#endif
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits == 53);
constexpr int n = 4, N = (n + 1) * (n + 2) * (n + 3) / 6;
constexpr double R = 1.000000000001, tiny = 1e-270;
struct Index {
  int a, b, c;
};
Index idx[N];
int by[n + 1], offs[n + 1][n + 1][n + 1], mul[N][N], len[N];
void init() {
  int h = 0;
  for (int d = 0; d <= n; d++) {
    for (int i = d; i >= 0; i--)
      for (int j = d - i; j >= 0; j--) {
        idx[h] = {i, j, d - i - j};
        offs[i][j][d - i - j] = h++;
      }
    by[d] = h;
  }
  for (int i = 0; i < N; i++) {
    auto [a, b, c] = idx[i];
    len[i] = by[n - a - b - c];
    for (int j = 0; j < len[i]; j++) {
      auto [x, y, z] = idx[j];
      mul[i][j] = offs[a + x][b + y][c + z];
    }
  }
}
// v indexes monomials by total degree. e bounds the sum of absolute
// errors in all coefficients, including those above degree four.
struct T {
  double v[N], e;
  T(double x = 0, double err = 0) : v{}, e(err) { v[0] = x; }
  double sum(int k = 0) const {
    double s = 0;
    for (int i = k; i < N; i++)
      s += abs(v[i]);
    return s;
  }
  double rad() const { return R * (sum(1) + e) + tiny; }
  double norm() const { return R * (sum() + e) + tiny; }
};
T operator+(const T &a, const T &b) {
  T c;
  for (int i = 0; i < N; i++)
    c.v[i] = a.v[i] + b.v[i];
  c.e = R * (a.e + b.e + 2e-15 * c.sum()) + tiny;
  return c;
}
T operator-(const T &a, const T &b) {
  T c;
  for (int i = 0; i < N; i++)
    c.v[i] = a.v[i] - b.v[i];
  c.e = R * (a.e + b.e + 2e-15 * c.sum()) + tiny;
  return c;
}
T operator*(double d, const T &a) {
  T c;
  for (int i = 0; i < N; i++)
    c.v[i] = a.v[i] * d;
  c.e = R * (abs(d) * a.e + 2e-15 * c.sum()) + tiny;
  return c;
}
T operator*(const T &a, const T &b) {
  T c;
  // tail[d] = l1 mass of terms of b above degree d.
  double tail[n + 1] = {}, lost = 0;
  for (int d = n - 1; d >= 0; d--) {
    tail[d] = tail[d + 1];
    for (int j = by[d]; j < by[d + 1]; j++)
      tail[d] += abs(b.v[j]);
  }
  for (int i = 0; i < N; i++) {
    auto [x, y, z] = idx[i];
    lost += abs(a.v[i]) * tail[n - x - y - z];
    for (int j = 0; j < len[i]; j++)
      c.v[mul[i][j]] += a.v[i] * b.v[j];
  }
  double A = a.sum(), B = b.sum();
  c.e = R * (lost + (A + a.e) * b.e + B * a.e + 1e-14 * A * B) + tiny;
  return c;
}
T sq(T a) { return a * a; }
T pi2(1.5707963267948966, 2e-16), fourpi(1.2732395447351627, 2e-16);
struct Fail {};
double upow(double x, int k) {
  double y = 1;
  for (int i = 0; i < k; i++)
    y *= x;
  return R * y + tiny;
}
T bounded(double d) { return T(d, 2e-15 * abs(d) + tiny); }
T series(T x, const T *coef, int m, double err) {
  x.v[0] = 0;
  T f = coef[m];
  for (int j = m - 1; j >= 0; --j)
    f = coef[j] + x * f;
  f.e = R * (f.e + err) + tiny;
  return f;
}
T root(T a, bool inv = false) {
  double m = a.v[0];
  if (!(m > .000001))
    throw Fail{};
  double q = R * a.rad() / m;
  if (!(q < .95))
    throw Fail{};
  T cf[n + 1];
  cf[0] = bounded(inv ? 1 / sqrt(m) : sqrt(m));
  for (int j = 1; j <= n; j++)
    cf[j] = cf[j - 1] * bounded(((inv ? -.5 : .5) - (j - 1)) / (j * m));
  return series(a, cf, n, R * cf[0].norm() * upow(q, n + 1) / (1 - q));
}
// Analytic functions on a small disk. Coefficients for sin and sinc
// via power series at zero, then translated to the expansion point.
T trig(T x, bool sinc = false) {
  double m = x.v[0], rad = x.rad();
  if (!(abs(m) + rad < 4))
    throw Fail{};
  T c[n + 1];
  for (int j = 0; j <= n; j++) {
    double p = 1, v = 0, s = 0;
    for (int i = 0; i <= 32; i++) {
      if ((i + j) % 2 == (sinc ? 0 : 1)) {
        double w = sinc ? p / (i + j + 1) : p;
        v += ((i + j) % 4 >= 2 ? -w : w);
        s += abs(w);
      }
      p *= m / (i + 1);
    }
    double fac = 1;
    for (int i = 2; i <= j; i++)
      fac *= i;
    c[j] = T(v / fac, (5e-14 * s + 1e-15) / fac);
  }
  double fac = 1;
  for (int i = 2; i <= n + 1; i++)
    fac *= i;
  return series(x, c, n, R * upow(rad, n + 1) / fac / (1 - rad / (n + 2)));
}
T atanunit(T a) {
  double m = a.v[0], rad = a.rad();
  if (!(m >= 0 && m < 5 && rad < .95))
    throw Fail{};
  // atan(m) via half angle twice and alternating power series.
  double v = m;
  for (int j = 0; j < 2; j++)
    v = v / (1 + sqrt(1 + v * v));
  double z = 0;
  for (int i = 20; i >= 0; i--)
    z = 1. / (2 * i + 1) - v * v * z;
  T c[n + 1];
  c[0] = T(4 * v * z, 1e-13);
  T inv = bounded(1 / (1 + m * m));
  c[1] = inv;
  for (int j = 2; j <= n; j++)
    c[j] = bounded(-1. / j) * inv * (2 * m * ((j - 1) * c[j - 1]) + (j - 2) * c[j - 2]);
  return series(a, c, n, R * upow(rad, n + 1) / ((n + 1) * (1 - rad)));
}
T slope(T scale, T numer, T denom) {
  return 1 - fourpi * atanunit(scale * root(numer) * root(denom, true));
}
T third(1. / 3, 3e-17);
// The seven charts of the five tetrahedra (Table 2). sp, sq_, sh, ss are sines with common and vanishing factors removed.
struct Chart {
  int i;
  T a, b, c, sp, sq_, sh, ss, f, g;
};
Chart chart(int i, T x, T y, T z) {
  // p=scale*P, q=scale*f*Q, h=scale*f*g^2*H
  T L, M, O, D, U, V, J, W;
  T scale = 1, f = x, g = 1, P, Q, H;
  if (i == 0 || i == 1) {
    L = 1 - x;
    O = x * (1 - y);
    M = x * y * (1 - z);
    D = x * y * z;
    Q = .5 - .25 * y * z;
    H = .5 * (1 - y) + .25 * y * z;
  } else if (i == 2) {
    L = 1 - x;
    g = y;
    O = x * sq(y) * (1 - z);
    M = x * (1 - sq(y));
    D = x * sq(y) * z;
    Q = .5 - .25 * sq(y) * z;
    H = .5 - .25 * z;
  } else if (i == 3) {
    L = 1 - x;
    g = y;
    O = x * sq(y);
    M = x * (1 - sq(y)) * (1 - z);
    W = x * (1 - sq(y)) * z;
    Q = .5 + third * .5 * (1 - sq(y)) * z;
    H = .5;
  } else if (i == 4) {
    L = 1 - x;
    g = y;
    M = x * (1 - sq(y)) * (1 - z);
    U = x * (1 - sq(y)) * z;
    D = x * sq(y);
    Q = (1 - sq(y)) * (.5 - third * .5 * z) + .25 * sq(y);
    H = .25;
  } else if (i == 5) {
    L = (1 - x) * (1 - z);
    V = (1 - x) * z;
    g = y;
    U = x * (1 - sq(y));
    D = x * sq(y);
    Q = third * (1 - sq(y)) + .25 * sq(y);
    H = .25;
  } else {
    J = 1 - x;
    V = x * (1 - z);
    g = y;
    f = z;
    scale = x;
    U = x * z * (1 - sq(y));
    D = x * z * sq(y);
    Q = third * (1 - sq(y)) + .25 * sq(y);
    H = .25;
  }
  T a = third * (W + U) + .5 * (D + V) + J, b = a + third * U + .5 * M, c = b + L + .5 * V;
  P = i == 6 ? .5 * (1 - z) + z * Q : L + .5 * (O + M + V) + .25 * D + third * (2 * W + U);
  T sum = P + f * (Q + sq(g) * H);
  auto S = [&](T u, T v) { return u * trig(pi2 * scale * v, true); };
  return {i, a, b, c, S(P, P), S(Q, f * Q), S(H, f * sq(g) * H), S(sum, sum), f, g};
}
int dim = 75;
// A row: f; delta (dl); a (aR); the matrices X and R, upper triangles by rows, for the functions p = (D, cos 3 pi v - cos pi v, (1-2v) S) and
// q = (v(1-v), sin pi v, S), where S is sigma; W = sum om l l', l = e - k.p, sum om = 1-g (the last om is the rest).
struct Par { double f, dl, aR, X[6], R[6]; int nl; double k[20][3], om[20]; } par;
T slack(Chart u, int sign) {
  auto [i, a, b, c, p, q, h, s, f, g] = u;
  // Before sign changes, these are 1 minus the interior angles in right angles.
  T t[] = {-1 * slope(g, s * h, p * q), slope(g, p * h, s * q), slope(f * g, q * h, s * p)};
  double N1 = dim - 1;
  T F = bounded(par.f), Gg = bounded(2. / (dim - 2)) * F, mu = 1.5 * F + .5 * Gg, aR = bounded(par.aR), beta = 2 * (F * (1 + F)) + .5 * (F * (F + Gg));
  T W1[3] = {0, 0, 0}, W2[3][3] = {}, rest = 1 - Gg;      // W = (1-g) e e' - W1 (e F' + F e') + W2 F F', F = p
  for (int q = 0; q < par.nl; q++) {
    T om = q + 1 < par.nl ? bounded(par.om[q]) : rest; rest = rest - om;
    for (int x = 0; x < 3; x++) {
      T z = om * bounded(par.k[q][x]); W1[x] = W1[x] + z;
      for (int y = 0; y < 3; y++) W2[x][y] = W2[x][y] + z * bounded(par.k[q][y]);
    }
  }
  T v[] = {a, b, c}, r[3], e[3], l[3], m[3], E[3][3], O[3][3];      // E: D, cos 3pi v - cos pi v, A.  O: v(1-v), sin pi v, S
  T dl = bounded(par.dl), eta = dl * (1 + dl);
  for (int j = 0; j < 3; j++) {
    T y = trig(pi2 * v[j]), C1 = 1 - 2 * sq(y), S1 = trig(2 * (pi2 * v[j]));
    r[j] = trig(pi2 * t[j]); e[j] = 1 - v[j];
    E[j][0] = v[j] - sq(y); E[j][1] = -4 * (C1 * sq(S1)); O[j][0] = v[j] * e[j]; O[j][1] = S1;
    O[j][2] = dl * (1 - eta * sq(root(O[j][0] + eta, true))); E[j][2] = (1 - 2 * v[j]) * O[j][2];      // S = dl q/(q+eta), A = (1-2v) S
    l[j] = 1 - dim * (v[j] + .5 * (F * E[j][0])); m[j] = e[j] - mu * E[j][0];
  }
  auto quad = [&](const double *M, T (&W)[3][3], int k, int o) {
    return W[k][0] * (bounded(M[0]) * W[o][0] + bounded(M[1]) * W[o][1] + bounded(M[2]) * W[o][2])
         + W[k][1] * (bounded(M[1]) * W[o][0] + bounded(M[3]) * W[o][1] + bounded(M[4]) * W[o][2])
         + W[k][2] * (bounded(M[2]) * W[o][0] + bounded(M[4]) * W[o][1] + bounded(M[5]) * W[o][2]);
  };
  T ans = a + b + c - bounded(3. / dim);
  for (int j = 0; j < 3; j++) {
    int k = j == 0 ? 1 : 0, o = j == 2 ? 1 : 2;
    int es = (i == 3 && j != 0) ? -1 : 1;                 // sign of the projected cosine at this pivot
    int ps = (i >= 4 + j) ? -1 : 1;                       // sign of 1-b-c
    T d1 = v[o] - v[k], d2 = ps * (1 - v[k] - v[o]);      // |b-c|, |1-b-c|
    T B0 = .5 * (d2 - d1) - 2 * ((v[k] - .5) * (v[o] - .5)), S0 = .5 * (1 - d1 - d2), DD = E[k][0] * E[o][0], r2 = sq(r[j]);
    T B = (1 + F) * B0 - beta * DD, C = (1 + F) * S0 - .5 * (F * (O[k][1] * O[o][1]));
    T W = (1 - Gg) * (e[k] * e[o]);
    for (int x = 0; x < 3; x++) W = W - W1[x] * (e[k] * E[o][x] + E[k][x] * e[o]) + E[k][x] * (W2[x][0] * E[o][0] + W2[x][1] * E[o][1] + W2[x][2] * E[o][2]);
    T X = (1 + F) * B0 + quad(par.X, E, k, o), KR = aR * S0 + quad(par.R, O, k, o);
    ans = ans - bounded(1. / (dim * N1)) * l[k] * l[o] - m[k] * m[o] * (r2 - bounded(1. / N1)) - W * ((j ? 1 : sign) * t[j] - r2) - B
        + (1 - r2) * X - es * (C * r[j] + KR * (t[j] - r[j]));
  }
  return ans;
}
struct Box {
  double lo[3], hi[3];
};
// A coefficient that is dropped because it is exactly zero (Appendix A.2) must be zero within its error bound. This is no step of the proof: it catches a wrong formula or a wrong zero.
double worstdrop = 0;
void dropped(int i, int sign, const Box &b, const T &val, int j) {
  double lim = val.e + 1e-12 * val.norm() + tiny;
  if (!isfinite(val.norm())) return;
  worstdrop = max(worstdrop, abs(val.v[j]));
  if (abs(val.v[j]) > lim) {
    printf("Not an exact zero: chart %d branch %d coefficient %d is %.3g, error bound %.3g, box %.9g %.9g %.9g\n", i, sign, j, val.v[j], lim, b.lo[0], b.lo[1], b.lo[2]);
    exit(5);
  }
}
int splitnext = -1;
int countok = 0, counttried = 0, maxlevel = 0;
// Each face coordinate increases inward from 0 or 1. Other coordinates
// use [-1,1] about the center. Face 0 means an interior coordinate.
int cert(int i, Box box, int sign) {
  int face[3] = {};
  T arg[3];
  for (int k = 0; k < 3; k++) {
    double a = box.lo[k], b = box.hi[k];
    face[k] = (a == 0) ? 1 : (b == 1) ? -1 : 0;
    arg[k].v[0] = face[k] == 1 ? a : face[k] == -1 ? b : (a + b) * .5;
    arg[k].v[k + 1] = face[k] == 1 ? b - a : face[k] == -1 ? a - b : (b - a) * .5;
  }
  int X = face[0], Y = face[1], Z = face[2];
  T val;
  splitnext = -1;
  try {
    auto ch = chart(i, arg[0], arg[1], arg[2]);
    if (i == 6 && sign == 1) {
      T test = ch.sp * ch.sq_ - ch.ss * ch.sh * sq(ch.g);
      if (test.v[0] > test.rad())
        return 1;
    }
    val = slack(ch, sign);
  } catch (Fail) {
    return 0;
  }
  // Exact coordinate factors. After these are removed, a nonzero
  // mask indicates vanishing at the specified face intersection.
  auto [a, b, c] =
      Index{X == 1, (i < 2 && Y == 1) || (i == 3 && Y == -1) || (i >= 2 && Y == 1 && sign == -1),
            i == 6 && Z == 1};
  // all perpendicular, equal slopes at a double line, and triple line
  int mask = 0;
  if (X == -1 && ((i < 2 && Y == 1) || (i == 3 && Y == -1))) {
    if (sign == 1 || i == 3)
      mask = 3;
    else if (Z == 1)
      mask = 7;
  }
  if (X == 1) {
    if (i < 2 && Z == -1)
      mask = 5;
    if (i == 4 && Y == -1)
      mask = 3;
    if (i == 5 && Y == -1 && Z == 1)
      mask = 7;
    if (i == 6 && Y == 1 && Z == -1 && sign == -1)
      mask = 7;
  }
  // Assign monomials to the first available factor. On [0,1],
  // positive higher terms may be dropped. Odd powers of centered
  // variables may have either sign.
  double gain[4] = {}, loss[4][3] = {}, pull[3] = {};
  for (int j = 0; j < N; j++) {
    auto [x, y, z] = idx[j];
    x -= a;
    y -= b;
    z -= c;
    if (x < 0 || y < 0 || z < 0) {
      dropped(i, sign, box, val, j);
      continue;
    }
    int group = 0;
    if (mask) {
      if ((mask & 1) && x) {
        group = 1;
        x--;
      } else if ((mask & 2) && y) {
        group = 2;
        y--;
      } else if ((mask & 4) && z) {
        group = 3;
        z--;
      } else {
        dropped(i, sign, box, val, j);
        continue;
      }
    }
    double coeff = val.v[j];
    if ((!X && (x % 2)) || (!Y && (y % 2)) || (!Z && (z % 2)))
      coeff = -abs(coeff);
    if (x + y + z == 0 || coeff < 0)
      gain[group] += coeff;
    if (coeff < 0) {
      if (x) loss[group][0] -= coeff;
      if (y) loss[group][1] -= coeff;
      if (z) loss[group][2] -= coeff;
    }
  }
  if (!isfinite(val.norm()))
    return 0;
  double threshold = val.e + 1e-12 * val.norm() + tiny;
  for (int k = 0; k <= 3; k++)
    if ((k == 0 ? !mask : mask & (1 << (k - 1))) && !(gain[k] > threshold))
      for (int q = 0; q < 3; q++) pull[q] += loss[k][q];
  // Which coordinate to halve next: the one that costs the lower bounds most if that cost dominates, else the widest (truncation error). Any choice is rigorous.
  if (pull[0] + pull[1] + pull[2] > threshold) splitnext = pull[0] >= pull[1] && pull[0] >= pull[2] ? 0 : pull[1] >= pull[2] ? 1 : 2;
  for (int k = 0; k <= 3; k++)
    if ((k == 0 ? !mask : mask & (1 << (k - 1))) && !(gain[k] > threshold)) {
      return 0;
    }
  return 1;
}
long maxn = 1L << 40;
// Look at every claimed exact zero from close by: boxes of side 2^-5 .. 2^-11 at the corners, edges and faces of the chart. cert() stops the program through dropped() if a coefficient that should vanish does not. No step of the proof.
int zerotest(int i, int sign) {
  int seen = 0;
  for (int s = 5; s <= 11; s++) {
    double h = ldexp(1., -s), at[] = {0, .125, .375, .625, 1 - h};
    for (double x : at) for (double y : at) for (double z : at)
      if (x == 0 || y == 0 || z == 0 || x == 1 - h || y == 1 - h || z == 1 - h) { cert(i, {{x, y, z}, {x + h, y + h, z + h}}, sign); seen++; }
  }
  return seen;
}
void prove(int i, Box box, int sign, int dep) {

  counttried++;
  if (counttried > maxn) { printf("Gave up %d %d %d near %.9g %.9g %.9g depth %d leaves %d\n", dim, i, sign, box.lo[0], box.lo[1], box.lo[2], dep, countok); exit(3); }
  maxlevel = max(maxlevel, dep);
  if (dep >= 6 && cert(i, box, sign)) {
    countok++;
    return;
  }
  if (dep > 70) {
    printf("Fail %d %d %d %.9g %.9g %.9g\n", dim, i, sign, box.lo[0], box.lo[1], box.lo[2]);
    exit(1);
  }
  double wd[3]; for (int q = 0; q < 3; q++) wd[q] = box.hi[q] - box.lo[q];
  for (int q = 0; q < 3; q++) if (!(wd[q] >= 0x1p-40)) { printf("Side below 2^-40: corners might be rounded\n"); exit(4); }      // so every corner and centre is an exact dyadic
  int k = dep < 6 ? dep % 3 : splitnext >= 0 ? splitnext : wd[0] >= wd[1] && wd[0] >= wd[2] ? 0 : wd[1] >= wd[2] ? 1 : 2;
  double m = (box.lo[k] + box.hi[k]) * .5;
  Box b = box;
  b.hi[k] = m;
  box.lo[k] = m;
  prove(i, b, sign, dep + 1);
  prove(i, box, sign, dep + 1);
}
// usage: check FILE d [chart sign]. Without a chart: all 13 cases. MAXN in the environment: give up after that many boxes (exit 3).
int main(int argc, char **argv) {
  if (fegetround() != FE_TONEAREST || argc < 3) return 1;
  FILE *fp = fopen(argv[1], "r"); int want = atoi(argv[2]); bool found = false;
  char line[4000];
  while (!found && fp && fgets(line, sizeof line, fp)) {
    char *q = line, *w; if (line[0] == '#') continue;
    dim = strtol(q, &w, 10); if (w == q || dim != want) continue;
    bool ok = true; auto num = [&]() { double z = strtod(q = w, &w); if (w == q) ok = false; if (*w == '/') z /= strtod(q = w + 1, &w); return z; };
    par.f = num(); par.dl = num(); par.aR = num();
    for (double &z : par.X) z = num();
    for (double &z : par.R) z = num();
    par.nl = (int)num(); if (!ok || par.nl < 1 || par.nl > 20) return 1;
    for (int k = 0; k < par.nl; k++) { for (double &z : par.k[k]) z = num(); if (k + 1 < par.nl) par.om[k] = num(); }
    found = ok;
  }
  if (!found) return 1;
  if (getenv("MAXN")) maxn = atol(getenv("MAXN"));
  feclearexcept(FE_ALL_EXCEPT);
  init();
  int total = 0;
  for (int i = 0; i < 7; i++)
    for (int sign : {-1, 1}) {
      if (i == 3 && sign > 0) continue;
      if (argc > 4 && (i != atoi(argv[3]) || sign != atoi(argv[4]))) continue;
      Box b = {{0, 0, 0}, {1, 1, 1}};
      if (i == 0) b.hi[1] = .75;
      if (i == 1) { b.lo[1] = .75; b.lo[2] = .25; }
      if (i == 2) b.hi[1] = .75;
      zerotest(i, sign);
      countok = counttried = maxlevel = 0;
      prove(i, b, sign, 0);
      total += countok;
      printf("d = %d  chart %d  sign %2d  accepted boxes %6d  halvings at most %d\n", dim, i, sign, countok, maxlevel);
      fflush(stdout);
    }
  if (fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) return 1;
  printf("%d boxes in total\n", total);
  puts(argc > 4 ? "Chart certified." : "All charts certified.");
}
