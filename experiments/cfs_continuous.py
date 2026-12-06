"""Finster's localised entropy on a CONTINUOUS proven minimiser.

Minimiser: Finster-Schiefeneder, arXiv:1012.1589, Example 6.1.  d rho = f d mu
on S^2 with f constant on three zonal bands, a generically timelike minimiser
for tau < 1.00157.  The measure is continuous in the polar angle, so Finster's
unsoftened definition (arXiv:2103.14980, Section 3.1) applies:

  time t = polar angle,  past set Omega^t = {theta <= t} = {z >= cos t}
  G(dt) = {U : gamma^{t0,t}(rho, U rho) changes sign for t in (t0-dt, t0+dt),
               or the same for U^{-1}}                         (his eq. GtDt)
  (Omega~', h) admissible iff the G(dt)-mean of the total gamma is zero
  S(h, V) = inf over admissible Omega~' of log mean exp(beta * gamma_V)

On supp(rho) the Lagrangian equals D = 2 tau^2 (1+c)(2 - tau^2 (1-c)), which is
quadratic in c = <x, R y>, and |L - D| <= 2 (tau^2-1)^2 ~ 2e-5 everywhere.  So
every double integral is an exact function of the mass, first and second
moments of the two regions.  The approximation L ~ D is checked by brute force.

Not implemented: the time cutoff eta (taken = 1); kappa (= 0, as in the paper
that proves minimality).  Past sets are level sets of time.  Regions V are
wedges in the azimuth ("cylinders": a spatial region times all of time).
"""
import numpy as np
from scipy.spatial.transform import Rotation

tau = 1.0015
a2 = 2*tau**4; a1 = 4*tau**2; a0 = 2*tau**2*(2 - tau**2)       # D = a0 + a1 c + a2 c^2
def D(c): return 2*tau**2*(1+c)*(2 - tau**2*(1-c))

def fz(z):
    return np.where(z >= 0.8, 5/3, np.where((z >= 0.2) & (z <= 0.4), 35/9,
           np.where((z >= -0.7) & (z <= -0.5), 40/9, 0.0)))

# ---- moments of {z > c} ∩ {phi in [pa, pb)} as cumulative sums over a z-grid
nz = 8000
zg = 1 - (np.arange(nz) + 0.5) * (2/nz)          # descending cell midpoints
dz = 2/nz
wz = fz(zg) * dz / 2                              # mass of each z-cell (all phi)
def wedge_cum(pa, pb):
    """cumulative (from z=1 downward) [m0, m(3), Q(3,3)] for the wedge; shape (nz+1, 13)"""
    w0 = (pb - pa)/(2*np.pi)
    C1 = (np.sin(pb) - np.sin(pa))/(2*np.pi); S1 = (np.cos(pa) - np.cos(pb))/(2*np.pi)
    C2 = ((pb-pa)/2 + (np.sin(2*pb) - np.sin(2*pa))/4)/(2*np.pi)
    S2 = ((pb-pa)/2 - (np.sin(2*pb) - np.sin(2*pa))/4)/(2*np.pi)
    CS = ((np.sin(pb)**2 - np.sin(pa)**2)/2)/(2*np.pi)
    s = np.sqrt(1 - zg**2)
    cols = [w0+0*zg, s*C1, s*S1, zg*w0,
            s*s*C2, s*s*CS, s*zg*C1,  s*s*CS, s*s*S2, s*zg*S1,  s*zg*C1, s*zg*S1, zg*zg*w0]
    M = np.stack(cols, 1) * wz[:, None]
    return np.vstack([np.zeros((1, 13)), np.cumsum(M, 0)])
def split(v):
    v = np.asarray(v); return v[..., 0], v[..., 1:4], v[..., 4:].reshape(v.shape[:-1] + (3, 3))
def idx_of(c): return int(round((1 - c)/dz))      # number of cells with z > c

full = wedge_cum(0, 2*np.pi)
print("checks on the minimiser: mass %.6f  |first moment| %.2e  max|Q - 1/3| %.2e"
      % (full[-1, 0], np.abs(full[-1, 1:4]).max(), np.abs(full[-1, 4:].reshape(3, 3) - np.eye(3)/3).max()))

def I(A, B, R):
    """∫_A∫_B D(<x, R y>) from moments.  A may carry leading axes (K,), R is (N,3,3). -> (..., N)"""
    A0, Am, AQ = split(A); B0, Bm, BQ = split(B)
    RB = np.einsum('nij,j->ni', R, Bm)                        # (N,3)
    RQR = np.einsum('nij,jk,nlk->nil', R, BQ, R)              # (N,3,3)
    return (a0 * A0[..., None] * B0 + a1 * np.einsum('...i,ni->...n', Am, RB)
            + a2 * np.einsum('...ij,nij->...n', AQ, RQR))

# ---- brute-force check of L ~ D on a coarse quadrature
rng = np.random.default_rng(0)
zc = 1 - (np.arange(200)+0.5)*0.01; ph = (np.arange(96)+0.5)*2*np.pi/96
Z, PH = np.meshgrid(zc, ph, indexing='ij'); W = (fz(Z)*0.01/2/96).ravel()
X = np.stack([np.sqrt(1-Z**2)*np.cos(PH), np.sqrt(1-Z**2)*np.sin(PH), Z], -1).reshape(-1, 3)
keep = W > 0; X, W = X[keep], W[keep]
t0 = np.arccos(0.3); z0 = 0.3                                  # the time cut, inside the middle band
worst = 0
for R in Rotation.random(4, random_state=1).as_matrix():
    c = X @ (X @ R.T).T
    past = X[:, 2] > z0
    for Lf in (lambda c: np.maximum(0, D(c)),):
        g = (W[past, None]*W[None, ~past]*Lf(c[np.ix_(past, ~past)])).sum() - (W[~past, None]*W[None, past]*Lf(c[np.ix_(~past, past)])).sum()
    Pm = full[idx_of(z0)]; Fm = full[-1] - Pm
    gm = I(Pm, Fm, R[None])[0] - I(Fm, Pm, R[None])[0]
    worst = max(worst, abs(g - gm))
print("moment formula vs brute-force max(0,D) quadrature, max abs difference: %.2e" % worst)

# ---- the group subset G(dt)
def gamma_vac(R, zc_x, zc_y):
    Px = full[idx_of(zc_x)]; Fx = full[-1] - Px; Py = full[idx_of(zc_y)]; Fy = full[-1] - Py
    return I(Px, Fy, R) - I(Fx, Py, R)

def group(dt, Nsamp, seed):
    R = Rotation.random(Nsamp, random_state=seed).as_matrix()
    lo, hi = np.cos(t0 - dt), np.cos(t0 + dt)
    def change(Rm): return gamma_vac(Rm, z0, lo) * gamma_vac(Rm, z0, hi) <= 0
    keep = change(R) | change(np.transpose(R, (0, 2, 1)))
    return R[keep], keep.mean()

def study(dt, beta, hs, wedges, Nsamp=1500000, seed=5, cap=20000):
    G, frac = group(dt, Nsamp, seed)
    G = G[:cap]
    print(f"\ndt = {dt}: G(dt) holds {len(G)} rotations, fraction {frac:.4f} of the group; beta = {beta}")
    Pv = full[idx_of(z0)]; Fv = full[-1] - Pv                 # vacuum past / future
    cg = np.arange(40, nz - 40, 80)                           # candidate cuts for Omega~' (grid indices)
    out = {}
    for name, h in hs:
        R = np.einsum('ij,njk->nik', h, G)                    # y -> h U y
        A = full[cg]; Ac = full[-1] - A                       # (K,13) past~' / its complement
        tot_mean = (I(A, Fv, R) - I(Ac, Pv, R)).mean(-1)      # (K,)
        sgn = np.sign(tot_mean); roots = np.nonzero(sgn[:-1]*sgn[1:] < 0)[0]
        res = []
        for r in roots:
            lam = tot_mean[r]/(tot_mean[r] - tot_mean[r+1])   # interpolate to the zero-mean cut
            def reg(cum):
                Ar = (1-lam)*cum[cg[r]] + lam*cum[cg[r+1]]; return Ar, cum[-1] - Ar
            At, Act = reg(full)
            gt = I(At, Fv, R) - I(Act, Pv, R)
            row = {'cut': (1-lam)*zg[cg[r]] + lam*zg[cg[r+1]], 'mean': gt.mean(), 'Stot': np.log(np.mean(np.exp(beta*gt)))}
            for wn, (pa, pb) in wedges:
                cumV = wedge_cum(pa, pb); Av, Avc = reg(cumV)
                gV = I(Av, Fv, R) - I(Avc, Pv, R); gVc = gt - gV
                row[wn] = (np.log(np.mean(np.exp(beta*gV))), np.log(np.mean(np.exp(beta*gVc))), gV.mean())
            res.append(row)
        out[name] = res
        for row in res:
            s = " | ".join(f"{wn}: S(V) {row[wn][0]:+.4f}, S(V^c) {row[wn][1]:+.4f}" for wn, _ in wedges)
            print(f"  h = {name:<14} cut z = {row['cut']:+.3f}  mean {row['mean']:+.1e}  S_total {row['Stot']:+.5f} | {s}")
    print("  infimum over the h tried:")
    Smin = min(row['Stot'] for res in out.values() for row in res)
    for wn, _ in wedges:
        sv = min(row[wn][0] for res in out.values() for row in res); svc = min(row[wn][1] for res in out.values() for row in res)
        print(f"     {wn}: S_total {Smin:+.5f}   S(V) <= {sv:+.4f}   S(V^c) <= {svc:+.4f}   E = S_total - S(V) - S(V^c) ~ {Smin - sv - svc:+.4f}")

def rot(axis, ang): return Rotation.from_rotvec(np.array(axis, float)*ang).as_matrix()
hs = [("identity", np.eye(3)), ("x-axis 0.1", rot([1,0,0], 0.1)), ("x-axis 0.3", rot([1,0,0], 0.3)),
      ("x-axis 0.8", rot([1,0,0], 0.8)), ("x-axis pi/2", rot([1,0,0], np.pi/2)), ("x-axis 2.5", rot([1,0,0], 2.5)),
      ("y-axis 0.3", rot([0,1,0], 0.3)), ("y-axis 0.8", rot([0,1,0], 0.8)), ("y-axis pi/2", rot([0,1,0], np.pi/2)),
      ("y-axis 2.5", rot([0,1,0], 2.5))] + \
     [(f"random {i}", m) for i, m in enumerate(Rotation.random(6, random_state=42).as_matrix())]
wedges = [("V=quarter", (0, np.pi/2)), ("V=half", (0, np.pi))]
study(0.05, 1.0, hs[:4] + hs[-2:], wedges, Nsamp=200000)

# ---- why G(dt) is everything: the total does not depend on U at all
R = Rotation.random(50000, random_state=8).as_matrix()
print("\ntotal gamma^{t0,t}(rho, U rho) over 50000 rotations, for three values of t:")
for zc in (0.25, 0.3, 0.35):
    g = gamma_vac(R, z0, zc)
    print(f"   cut z = {zc}: mean {g.mean():+.6f}  std {g.std():.1e}   predicted nu0*(rho(past t0) - rho(past t)) = "
          f"{(a0 + a2/3)*(full[idx_of(z0), 0] - full[idx_of(zc), 0]):+.6f}")

# ---- the main table: whole group (= G(dt) here), h drops out, level-set past sets force past~ = past
print("\nlocalised and entanglement entropies, 8 independent batches of 100000 rotations")
print("   (S_total = 0 exactly; admissible level sets are those of equal volume, i.e. past~ = past)")
for beta in (1.0, 5.0):
    for z0_ in (0.3, 0.9, -0.6):
        Pv = full[idx_of(z0_)]; Fv = full[-1] - Pv
        for wn, (pa, pb) in [("quarter", (0, np.pi/2)), ("half", (0, np.pi)), ("tenth", (0, 0.2*np.pi))]:
            cumV = wedge_cum(pa, pb); Av = cumV[idx_of(z0_)]; Avc = cumV[-1] - Av
            vals = []
            for sd in range(8):
                Rb = Rotation.random(100000, random_state=100 + sd).as_matrix()
                gV = I(Av, Fv, Rb) - I(Avc, Pv, Rb)
                gt = I(Pv, Fv, Rb) - I(Fv, Pv, Rb)
                sV = np.log(np.mean(np.exp(beta*gV))); sVc = np.log(np.mean(np.exp(beta*(gt - gV))))
                vals.append((sV, sVc, -sV - sVc, gV.mean(), gV.std()))
            v = np.array(vals); m = v.mean(0); se = v.std(0)/np.sqrt(8)
            print(f"   beta {beta}  time cut z0 {z0_:+.1f}  V = {wn:<7}: S(V) {m[0]:+.5f}+-{se[0]:.5f}  S(V^c) {m[1]:+.5f}+-{se[1]:.5f}"
                  f"  E {m[2]:+.5f}+-{se[2]:.5f}   (mean gamma_V {m[3]:+.1e}, std {m[4]:.3f})")
