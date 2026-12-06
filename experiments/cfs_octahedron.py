"""Entanglement-shaped quantity on a PROVEN minimiser of the causal action.

Finster-Schiefeneder (arXiv:1012.1589, Cor. 6.1): on the sphere model (f=2, n=1)
with tau <= sqrt(2), the octahedron with equal weights 1/6 is a minimiser.
Their Lagrangian L = max(0, D), D = 2 tau^2 (1+c)(2 - tau^2 (1-c)), c = <x,y>
(operators normalised to trace 2; kappa = 0).

Vacuum and interacting measure are both the octahedron (a rotated copy is again
a minimiser and the rotation is absorbed into the Haar average).
Admissibility (zero Haar mean of the total gamma) holds iff |past~| = |past|,
because the Haar mean of L(x, R y) is the same for every pair.
We enumerate EVERY admissible (past~, past, V) and report the sign of
excess = cgf(X+Y) - cgf(X) - cgf(Y),  X = beta*gamma_V, Y = beta*gamma_{V^c}."""
import itertools, sys
import numpy as np
from scipy.spatial.transform import Rotation

def L(c, tau): return np.maximum(0.0, 2*tau**2*(1+c)*(2 - tau**2*(1-c)))

pts = np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], float)
w = 1/6
N = 20000
R = Rotation.random(N, random_state=7).as_matrix()
Ry = np.einsum('nij,mj->nmi', R, pts)
C = np.einsum('ki,nmi->nkm', pts, Ry)          # (N,6,6): <x_k, R y_m>
subsets = [np.array(b, bool) for b in itertools.product([0,1], repeat=6)]
proper = [s for s in subsets if 0 < s.sum() < 6]

def run(tau, beta, nb=10):
    Lm = L(C, tau) * w * w
    # sanity: octahedron is a minimiser with action nu0 (tau <= sqrt 2)
    act = (L(pts @ pts.T, tau) * w * w).sum(); nu0 = 4*tau**2 - 4*tau**4/3
    neg = pos = unres = 0; lo = (0, None); hi = (0, None); worst_mean = 0.0
    for past in proper:
        plus = Lm[:, :, ~past].sum(-1); minus = Lm[:, :, past].sum(-1)
        for pastt in subsets:
            if pastt.sum() != past.sum(): continue
            per_x = np.where(pastt[None, :], plus, -minus)        # (N,6)
            worst_mean = max(worst_mean, abs(per_x.sum(-1).mean()))
            E = np.exp(beta * per_x)                                # per-point factors
            for V in proper:
                eX = E[:, V].prod(-1); eY = E[:, ~V].prod(-1)
                def ex(a, b): return np.log((a*b).mean()) - np.log(a.mean()) - np.log(b.mean())
                val = ex(eX, eY)
                parts = [ex(a, b) for a, b in zip(np.array_split(eX, nb), np.array_split(eY, nb))]
                se = np.std(parts) / np.sqrt(nb)
                if val < -4*se: neg += 1
                elif val > 4*se: pos += 1
                else: unres += 1
                if val < lo[0]: lo = (val, (pastt.copy(), past.copy(), V.copy(), se))
                if val > hi[0]: hi = (val, (pastt.copy(), past.copy(), V.copy(), se))
    print(f"tau={tau:.4f} beta={beta}: action {act:.6f} vs nu0 {nu0:.6f} | "
          f"negative {neg}, positive {pos}, unresolved {unres} | "
          f"max |Haar mean of total gamma| {worst_mean:.2e}")
    for name, (v, cfg) in (("most negative", lo), ("most positive", hi)):
        if cfg is None: continue
        f = lambda m: "".join("1" if b else "0" for b in m)
        print(f"   {name}: {v:+.5f} +- {cfg[3]:.5f}  past~={f(cfg[0])} past={f(cfg[1])} V={f(cfg[2])}")

for tau in (1.2, np.sqrt(2)):
    for beta in (1.0, 5.0):
        run(tau, beta)
