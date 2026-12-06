"""Octahedron minimiser, with Finster's setup restricted in two ways.

A. Past sets must be half-space cuts {x : <x,n> > c} of the octahedron
   ("the past of a hypersurface"), for both the vacuum past set and the
   minimisation variable.  Whole rotation group, so h drops out.
B. In addition the group is restricted to a thin shell around
   G^{t0} = {U : gamma^{Omega,Omega}(rho, U rho) = 0}, his set in the
   infinite-dimensional definition.  Only h = identity is used, so the
   localised values are UPPER bounds on his infimum; S_total >= 0 regardless.
"""
import itertools
import numpy as np
from scipy.spatial.transform import Rotation

def L(c, tau): return np.maximum(0.0, 2*tau**2*(1+c)*(2 - tau**2*(1-c)))
pts = np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], float); w = 1/6
f = lambda m: "".join("1" if b else "0" for b in m)
subsets = [np.array(b, bool) for b in itertools.product([0,1], repeat=6)]
proper = [s for s in subsets if 0 < s.sum() < 6]

# half-space cuts, found by brute force over directions (ties excluded)
rng = np.random.default_rng(5)
cuts = set()
for _ in range(20000):
    n = rng.normal(size=3); p = pts @ n; order = np.argsort(-p)
    for k in range(1, 6):
        if p[order[k-1]] - p[order[k]] > 1e-9:
            m = np.zeros(6, bool); m[order[:k]] = True; cuts.add(f(m))
cuts = sorted(cuts)
cutmasks = [np.array([c == "1" for c in s]) for s in cuts]
print(f"half-space cuts of the octahedron: {len(cuts)} of 62 proper subsets;"
      f" by size {[sum(1 for m in cutmasks if m.sum()==k) for k in range(1,6)]}")

def per_point(Lm, pastt, past):
    plus = Lm[:, :, ~past].sum(-1); minus = Lm[:, :, past].sum(-1)
    return np.where(pastt[None, :], plus, -minus)             # (N,6)

def cgf(a): return np.log(np.mean(a))

tau, beta = 1.2, 5.0
print(f"tau={tau} beta={beta}\n")

# ---------------- A: whole group, half-space past sets
print("A. whole group, past sets = half-space cuts")
seeds = (21, 22, 23, 24, 25, 26); N = 15000
reps = [m for m in cutmasks if f(m) in ("100000", "101000", "101010", "001111", "011111")]
rows = {f(p): [] for p in reps}; locneg = {f(p): [] for p in reps}; stots = {f(p): [] for p in reps}
for sd in seeds:
    R = Rotation.random(N, random_state=sd).as_matrix()
    C = np.einsum('ki,nmi->nkm', pts, np.einsum('nij,mj->nmi', R, pts))
    Lm = L(C, tau) * w * w
    for past in reps:
        adm = [m for m in cutmasks if m.sum() == past.sum()]
        Es = [np.exp(beta * per_point(Lm, pt, past)) for pt in adm]
        Stot = min(cgf(E.prod(-1)) for E in Es)
        SV = np.array([min(cgf(E[:, V].prod(-1)) for E in Es) for V in proper])
        idx = {f(V): i for i, V in enumerate(proper)}
        SVc = np.array([SV[idx[f(~V)]] for V in proper])
        rows[f(past)].append(Stot - SV - SVc); locneg[f(past)].append(SV); stots[f(past)].append(Stot)
for past in reps:
    E = np.array(rows[f(past)]); SV = np.array(locneg[f(past)])
    m, se = E.mean(0), E.std(0)/np.sqrt(len(seeds)); sm, sse = SV.mean(0), SV.std(0)/np.sqrt(len(seeds))
    print(f"  vacuum past {f(past)} ({len([c for c in cutmasks if c.sum()==past.sum()])} admissible cuts): "
          f"S_total {np.mean(stots[f(past)]):+.4f} | localised S(V): {(sm < -4*sse).sum()} neg, {(sm > 4*sse).sum()} pos, "
          f"range [{sm.min():+.3f}, {sm.max():+.3f}] | E: {(m < -4*se).sum()} neg, {(m > 4*se).sum()} pos, "
          f"range [{m.min():+.3f}, {m.max():+.3f}]")

# ---------------- B: thin shell around G^{t0}, h = identity
print("\nB. group restricted to |gamma^{Omega,Omega}(rho, U rho)| < eps, h = identity (upper bounds)")
Nbig = 1500000
R = Rotation.random(Nbig, random_state=99).as_matrix()
C = np.einsum('ki,nmi->nkm', pts, np.einsum('nij,mj->nmi', R, pts))
Lall = L(C, tau) * w * w
for frac in (0.02, 0.002):
  print(f"  shell half-width = {frac} of max |gamma|")
  for past in reps:
    g0 = per_point(Lall, past, past).sum(-1)
    gmax = np.abs(g0).max()
    if gmax < 1e-12:
        keep = np.ones(Nbig, bool); note = " (total gamma is identically zero: G^t0 is the whole group)"
    else:
        keep = np.abs(g0) < frac * gmax; note = ""
    Lm = Lall[keep]
    scale = np.abs(per_point(Lm, past, past)).sum(-1).mean()
    adm = [pt for pt in cutmasks if abs(per_point(Lm, pt, past).sum(-1).mean()) < 0.02 * scale]
    Es = [np.exp(beta * per_point(Lm, pt, past)) for pt in adm]
    Stot = min(cgf(E.prod(-1)) for E in Es)
    SV = np.array([min(cgf(E[:, V].prod(-1)) for E in Es) for V in proper])
    idx = {f(V): i for i, V in enumerate(proper)}
    SVc = np.array([SV[idx[f(~V)]] for V in proper])
    E = Stot - SV - SVc
    # the single configuration (past~ = past, h = e), where the total is ~0 on the shell
    E0 = np.exp(beta * per_point(Lm, past, past))
    ex0 = np.array([cgf(E0.prod(-1)) - cgf(E0[:, V].prod(-1)) - cgf(E0[:, ~V].prod(-1)) for V in proper])
    print(f"    vacuum past {f(past)}: shell keeps {keep.sum()} of {Nbig}{note}; {len(adm)} admissible cuts")
    print(f"       S_total(h=e) {Stot:+.4f} | localised upper bounds: {(SV < -1e-3).sum()} neg, {(SV > 1e-3).sum()} pos, "
          f"range [{SV.min():+.3f}, {SV.max():+.3f}] | E(h=e): {(E < -1e-3).sum()} neg, {(E > 1e-3).sum()} pos")
    print(f"       integrand at past~ = past: {(ex0 < -1e-3).sum()} neg, {(ex0 > 1e-3).sum()} pos, range [{ex0.min():+.3f}, {ex0.max():+.3f}]")
