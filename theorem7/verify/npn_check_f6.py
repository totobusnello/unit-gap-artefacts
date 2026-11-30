#!/usr/bin/env python3
"""The ten classes of f6_nonlift_chain.csv: pairwise NPN-distinct, six essential variables, not lifts.

Pure Python, no solver. Three checks, each printed:

(1) Exact NPN canonical form at n = 6 by brute force over the whole group (720 input permutations x 64
    input negations x 2 output negations), smallest integer. Before it is trusted, a control (a random
    group element applied to a class must give the same canonical form) and a violator (6-variable
    parity must give a canonical form different from all ten).
(2) Every class depends on all six variables.
(3) No class has a canalizing literal. A lift z AND x_new or z OR x_new (with any input or output
    negation) has one, and having one is NPN-invariant, so none of the ten lies in the lift closure of F5.
    The 167 classes of that closure at n = 6 are all lifts, so the ten add to them: F6 >= 177.

It also rebuilds each example truth table from its seed in F5 and the split recorded in the CSV
(x_j := x_j AND x5, or x_j := x_j OR x5) and checks that it lands in the stated class.

Usage: python3 npn_check_f6.py      -> last line RESULT=TEN_DISTINCT_NONLIFT, exit 0
"""
import csv
import itertools
import os
import random
import sys

N = 6
R = 1 << N
FULL = (1 << R) - 1
HERE = os.path.dirname(os.path.abspath(__file__))


def rowmap(p, m):
    out = []
    for r in range(R):
        s = 0
        for i in range(N):
            if (r >> i) & 1:
                s |= 1 << p[i]
        out.append(s ^ m)
    return out


MAPS = [rowmap(p, m) for p in itertools.permutations(range(N)) for m in range(R)]


def apply(t, mp):
    v = 0
    for r in range(R):
        if (t >> r) & 1:
            v |= 1 << mp[r]
    return v


def canon(t):
    best = None
    for mp in MAPS:
        v = apply(t, mp)
        for w in (v, v ^ FULL):
            if best is None or w < best:
                best = w
    return best


def split(seed5, j, op):
    """Truth table of seed5(x0..x4) with x_j replaced by (x_j op x5), as a 64-bit integer."""
    t = 0
    for r in range(R):
        x = [(r >> i) & 1 for i in range(N)]
        xj = (x[j] & x[5]) if op == "AND" else (x[j] | x[5])
        r5 = sum(((xj if i == j else x[i]) << i) for i in range(5))
        t |= ((seed5 >> r5) & 1) << r
    return t


rows = list(csv.DictReader(open(os.path.join(HERE, "f6_nonlift_chain.csv"))))
S = [row["npn_canon_n6"] for row in rows]
assert len(S) == 10, f"expected 10 rows, found {len(S)}"

C = {h: canon(int(h, 16)) for h in S}
random.seed(7)
for h in S[:3]:
    t2 = apply(int(h, 16), random.choice(MAPS)) ^ random.choice((0, FULL))
    assert canon(t2) == C[h], "control failed: a group element changed the canonical form"
parity = sum(1 << r for r in range(R) if bin(r).count("1") % 2)
assert canon(parity) not in C.values(), "violator failed: parity collides with a listed class"
print("control and violator ok")

print("distinct canonical forms:", len(set(C.values())), "of", len(S))
stated = sum(C[h] == int(h, 16) for h in S)
print("rows whose npn_canon_n6 is its own canonical form:", stated, "of", len(S))

seeds_ok = 0
for row in rows:
    seed, var, op = row["seed_f5"], row["split_input"], row["split_op"]
    t = split(int(seed, 16), int(var.lstrip("x")), op)
    ok = t == int(row["example_tt_n6"], 16) and canon(t) == C[row["npn_canon_n6"]]
    seeds_ok += ok
    print(f"{row['npn_canon_n6']}  seed {seed} with {var} := {var} {op} x5 -> {hex(t)}  {'ok' if ok else 'MISMATCH'}")

nonlift = 0
for h in S:
    t = int(h, 16)
    bits = [(t >> r) & 1 for r in range(R)]
    essential = all(any(bits[r] != bits[r ^ (1 << i)] for r in range(R)) for i in range(N))
    canalizing = any(len({bits[r] for r in range(R) if ((r >> i) & 1) == b}) == 1
                     for i in range(N) for b in (0, 1))
    print(h, "6 essential" if essential else "NOT ESSENTIAL",
          "canalizing" if canalizing else "no canalizing literal")
    nonlift += essential and not canalizing

ok = len(set(C.values())) == 10 and stated == 10 and seeds_ok == 10 and nonlift == 10
print("RESULT=" + ("TEN_DISTINCT_NONLIFT" if ok else "FAIL"))
sys.exit(0 if ok else 1)
