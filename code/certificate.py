"""Exact finite five-particle energy comparisons. Uses Python's standard library."""
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path


def energy_certificate(weight):
    exponents = ((10, Q(1)), (64, weight))

    def kernel(t):
        return sum(w / (1 - t)**n for n, w in exponents)

    def energy(x, y):
        return (2 * kernel(-x) + 2 * kernel(-y) + 4 * kernel(x * y)
                + kernel(2*x*x - 1) + kernel(2*y*y - 1))

    h = Q(1, 15)
    A = sum(4*w*n / (1+h)**(n+1) for n, w in exponents)
    B = sum(w*(4 + Q(2, 2**n))*n / (1-h*h)**(n+1) for n, w in exponents)
    witness = energy(Q(1, 50), Q(1, 5))
    bipyramid = kernel(Q(-1)) + 3*kernel(Q(-1, 2)) + 6*kernel(Q(0))
    assert bipyramid == energy(Q(0), Q(1, 2))
    assert B > 0
    lower = energy(h, h) - (A-2*B*h)**2 / (4*B)
    return witness, bipyramid, lower


def exp_enclosure(x, n=40):
    """Rational Taylor bounds for positive x, with a geometric tail."""
    terms = [x**k / factorial(k) for k in range(n+2)]
    assert 0 < x < n+2
    partial = sum(terms[:-1])
    return partial, partial + terms[-1] / (1-x/(n+2))


def log_enclosure(y):
    z = (y-1)/(y+1)
    center = 2*sum(z**(2*j+1)/(2*j+1) for j in range(24))
    radius = 2*abs(z)**49 / (49*(1-z*z))
    return center-radius, center+radius


def transition_enclosure():
    q0, q1 = Q("0.33063196"), Q("0.33063198")
    left, right = Q("0.12773629"), Q("0.12773632")
    for q, sign in [(q0, 1), (q1, -1)]:
        v = Q(3,2)-q
        lo_v, hi_v = log_enclosure(v)
        lo_q, hi_q = log_enclosure(q)
        if sign > 0:
            assert 2*v*lo_v + q*lo_q > 0
        else:
            assert 2*v*hi_v + q*hi_q < 0
    # q rises and both positive factors in its denominator decrease.
    assert left < q0 / (-2*log_enclosure(q0)[0]*(Q(3,2)-q0))
    assert q1 / (-2*log_enclosure(q1)[1]*(Q(3,2)-q1)) < right
    return [str(left), str(right)]


def main():
    data = json.loads((Path(__file__).resolve().parents[1] / "verification" /
                       "witness.json").read_text(encoding="utf-8"))
    gram = [[Q(v) for v in row] for row in data["gram"]]
    heights = list(map(Q, data["latitudes"]))
    assert heights == [1, -Q(1, 50), -Q(1, 50), -Q(1, 5), -Q(1, 5)]
    assert data["normalized_riesz_powers"] == [10, 64]
    assert list(map(Q, data["weight_interval"])) == [Q(3, 10), Q(2, 5)]
    for i in range(5):
        for j in range(5):
            g = heights[i] * heights[j]
            if i == j:
                g = Q(1)
            elif {i, j} in ({1, 2}, {3, 4}):
                g = 2 * heights[i]**2 - 1
            assert gram[i][j] == g
    rows = ((Q(3,10), 3,43), (Q(1,3),12,35), (Q(2,5),30,3))
    output = []
    for w, required_t, required_s in rows:
        witness, bipyramid, square = energy_certificate(w)
        assert witness == sum((1-gram[i][j])**-10 + w*(1-gram[i][j])**-64
                              for i in range(5) for j in range(i+1, 5))
        assert bipyramid - witness > Q(required_t,1000)
        assert square - witness > Q(required_s,1000)
        assert witness < 5*Q(4,3)**10
        if w == Q(1,3):
            assert witness < Q(8041,1000) < Q(8053,1000) < bipyramid
            assert square > Q(8076,1000)
        output.append(dict(weight=str(w), witness=float(witness),
                           bipyramid=float(bipyramid), square_lower=float(square),
                           strict_bipyramid_gap=str(Q(required_t,1000)),
                           strict_square_gap=str(Q(required_s,1000))))
    for x, upper in [(Q(2),8),(Q(2,3),2),(Q(4,5),Q(9,4))]:
        assert exp_enclosure(x)[1] < upper
    for x, lower in [(Q(4),50),(Q(40,9),64),(Q(32,5),500)]:
        assert exp_enclosure(x)[0] > lower
    assert Q(40,21)+Q(1,25)+Q(8,250) < 2 < Q(16,9)+Q(64,250)
    print(json.dumps(dict(finite_certificate=output, critical_example_checks="passed",
                          equal_weight_threshold_bracket=transition_enclosure()),
                     indent=2))


if __name__ == "__main__":
    main()
