"""Independent multi-start search on five free unit vectors. Reproduce with Python, NumPy, SciPy."""
import argparse
from collections import Counter
from itertools import permutations
import json
from pathlib import Path

import numpy as np
from scipy.optimize import minimize, root
from scipy.special import logsumexp

ROOT = Path(__file__).resolve().parent
I, J = np.triu_indices(5, 1)


def score_and_gradient(raw):
    v = raw.reshape(5, 3)
    lengths = np.linalg.norm(v, axis=1)
    x = v / lengths[:, None]
    d = x[I] - x[J]
    gaps = np.einsum('ij,ij->i', d, d) / 2
    if np.min(gaps) <= 0:
        return 1e10, np.zeros(15)
    logs = -np.log(gaps)
    terms = np.r_[10*logs, 64*logs-np.log(3.)]
    score = logsumexp(terms)
    mass = np.exp(terms-score)
    slopes = (10*mass[:10]+64*mass[10:]) / gaps
    grad = np.zeros_like(v)
    np.add.at(grad, I, slopes[:,None] * x[J])
    np.add.at(grad, J, slopes[:,None] * x[I])
    radial = (grad*x).sum(axis=1)
    return score, ((grad-radial[:,None]*x)/lengths[:,None]).ravel()


def points(a, b):
    return np.array([[0,0,1],[np.sqrt(1-a*a),0,-a],[-np.sqrt(1-a*a),0,-a],
                     [0,np.sqrt(1-b*b),-b],[0,-np.sqrt(1-b*b),-b]])


def reduced_gradient(h):
    a, b = h
    def slope(g):
        return 10*(1-g)**-11 + (64/3)*(1-g)**-65
    return [-2*slope(-a)+4*b*slope(a*b)+4*a*slope(2*a*a-1),
            -2*slope(-b)+4*a*slope(a*b)+4*b*slope(2*b*b-1)]


def gram_distance(g, ref):
    return min(abs(g-ref[np.ix_(p,p)]).max() for p in permutations(range(5)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--starts', type=int, default=600)
    parser.add_argument('--seed', type=int, default=113005)
    parser.add_argument('--out', type=Path, default=ROOT/'search.json')
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    h = root(reduced_gradient, [.02,.2],tol=1e-12).x
    trial = points(*h)
    refs,counts,success,residuals = [],Counter(),0,[]
    energies = []
    for k in range(args.starts):
        start = rng.normal(size=(5,3))
        start /= np.linalg.norm(start,axis=1)[:,None]
        # The freedom to rotate all five points is retained in each solve.
        fit = minimize(score_and_gradient, start.ravel(), method='L-BFGS-B', jac=True,
                       options=dict(ftol=5e-15, gtol=1e-10, maxiter=1200,maxls=50))
        x = fit.x.reshape(5,3)
        x /= np.linalg.norm(x,axis=1)[:,None]
        v,g = score_and_gradient(x.ravel())
        e = float(np.exp(v))
        success += int(fit.success)
        residuals.append(float(np.max(abs(g))))
        energies.append(e)
        group = next((idx for idx,(E,_) in enumerate(refs) if abs(e-E)<1e-7),None)
        if group is None:
            group=len(refs); refs.append((e,x.copy()))
        counts[group]+=1
    result=dict(seed=args.seed, starts=args.starts, solver_success=success,
                reduced_depths=h.tolist(), lowest_numerical_energy=min(energies),
                largest_final_log_energy_gradient=max(residuals),
                stationary_families=[dict(energy=e,starts=counts[i],gram=(v@v.T).tolist(),
                     gram_distance_to_two_depth_candidate=gram_distance(v@v.T,trial@trial.T))
                    for i,(e,v) in sorted(enumerate(refs), key=lambda pair:pair[1][0])])
    args.out.write_text(json.dumps(result, indent=2)+'\n',encoding='utf8')
    print(h,[(r['energy'],r['starts']) for r in result['stationary_families']])
if __name__=='__main__':
    main()

