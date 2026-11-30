# unit-gap-verify

Reproducible, machine-checkable artifacts for the unit-gap / forced-reconvergence results in
And-Inverter-Graph exact synthesis: the refutation of Theorem 7 of *The Unit Gap*
(arXiv:2603.08033) and the positive structure that replaces it — a family of gap = 1 functions
whose *every* size-optimal circuit is forced to reconverge (the **forced-reconvergence family**).

**Start with [`VERIFY.md`](VERIFY.md)** — setup, one-command reproduction, and a zero-setup
`drat-trim` spot check.

- [`proofs/`](proofs/) — the Lift Theorem (full proof) and the synthesis note (refutation →
  positive structure → non-lift classes), with honest scope.
- [`encoder/`](encoder/) — the AIG exact-synthesis SAT encoder + an independent `verify_circuit`.
- [`verify/`](verify/) — reproduction scripts, the certificate manifest (CNF SHAs), and tiny
  sample certificates.

## What is established

At n = 4 the family has exactly six NPN classes, exhaustively. The Lift Theorem (a paper proof,
corroborated by certificates at n = 4, 5 and 6) makes it non-empty at every n ≥ 4, and it covers both
`z ∧ x_new` and `z ∨ x_new`. At n = 5 there are **at least 85** distinct classes — **eleven** in
the lift closure plus **seventy-four** non-lifts — so the family is strictly richer than its own closure
and is not one small case propagated by a construction. All 85 are checked pairwise distinct by exhaustive
canonicalisation over the full 7680-element NPN group, in pure Python with no solver involved.
At n = 6 there are at least 177: the 167 classes of the lift closure of those 85, and ten non-lifts from a construction of
Mohamad Al-Zawahreh (2026-11-30; see *Six variables* below).

The closure holds eleven rather than six because both lift directions are counted: 6 + 6 with exactly
one collision, which happens at the single NP-self-complementary class among the six — `OR-lift(z)` is
NPN-equivalent to `AND-lift(¬z)`, so the two lifts of `z` coincide precisely when `¬z` is NP-equivalent
to `z`. The counter asserts that explanation class by class. An earlier version of this file said "at
least ten": the count was low because the counting script generated only the AND-lifts, which Kirill
Krinkin spotted on 2026-08-11 while checking these artefacts without running a solver.

**All seventy-four non-lifts carry a forced-multi certificate produced with no symmetry breaking at
all**. Sixty-three of them have their CNF hash pinned in the manifest; the four from the level-9
slice below are recorded in `verify/fatia_nivel9.csv` instead, with the solver time and the ceiling
each ran under, which is less than a pinned hash and is said so here rather than implied otherwise.
The fifth from level 9 is recorded in `verify/fatia_nivel9_beside178e_fila2.csv`, with the hash of its
forced-multi proof.
The two of the second level-9 slice (2026-11-17) are recorded in `verify/fatia_nivel9_queda8_cert.csv`, with the
full SHA-256 of each forced-multi proof.
Two of the sixty-three were, until 2026-08-12, certified
only through a proved WLOG gate-ordering; re-running their at-most-one-shared query with the ordering
switched off closed both — UNSAT in 214 s and 180 s, `drat-trim` `s VERIFIED`. So **`F₅ ≥ 85` needs no
symmetry-breaking argument**, and the earlier split between certified and lemma-assisted counts is
retired. Nothing in this bundle rests on that ordering. What the bundle pins is the subset of chains it still
has: the `opt = 8` census proofs were deleted once `drat-trim` verified them and their SHA-256 was
recorded, because each regenerates from its CNF in about 200 s. `VERIFY.md` carries the commands and
`manifest.csv` the hashes. The headline
never depended on any of it anyway: refuting "the family is only its lift closure" needs one
non-canalizing witness, and there are six. The other sixty-two non-lifts sit outside the closure by
canonical form rather than by canalization, which is a different and weaker reason to be outside it —
enough for the count, not needed for the refutation.

Four of those non-lifts are the cheapest members known, and they came from settling a question the earlier
counts left open: how few gates can such a function have? An edge-counting argument bounds it below —
a size-optimal circuit on `n` essential variables has `2K` input edges, of which `n + K − 1` are spent
keeping every non-output vertex alive, so two gates of fan-out ≥ 2 force `K ≥ n + 1`, hence `opt ≥ 6`
at `n = 5`. Level 6 turns out to be empty: enumerating all of its 62 400 candidates with `gap = 1`, every
single one admits a size-optimal circuit with just **one** reconvergence. Level 7 is not empty. Its
exhaustive scan yields six classes, two of which are the two lifts of the one `n = 4` class that costs
six gates — exactly what the closure theorem predicts — and four of which are new:

| class | weight | `opt` | `tree` |
|---|---|---|---|
| `0x0001aac9` | 9/32 | 7 | 8 |
| `0x0003dcde` | 13/32 | 7 | 8 |
| `0x0007a8a7` | 11/32 | 7 | 8 |
| `0x000ff3fd` | 17/32 | 7 | 8 |

Each carries its own chain with no ordering argument: `opt` by UNSAT at `k = 1..6`, every leg
`drat-trim` `s VERIFIED`, plus a re-simulated model at `k = 7`; `tree = 8` by a formula-mode UNSAT at
`k = 7` and a witness at `k = 8`; forced-multi by an at-most-one-shared UNSAT, also VERIFIED. So **the
cheapest forced-multi function with unit gap on five essential variables costs exactly seven gates**,
against `opt` of 8 or 9 for every witness held before.

Essentiality is part of the statement, not a footnote. Without it the claim is false: pad the n = 4
witness with an inert fifth variable and you get `0x03de03de`, forced-multi with unit gap at `opt = 6`,
certified on the same chain (`verify/sample_certs/n5_0x03de03de_opt_k1..4`). That function is the n = 4
phenomenon in five-variable clothing, which is what the qualifier is there to exclude.

Two things that scan does *not* establish, and the distinction matters. `F₅ ≥ 85` rests on the
certificates alone — the enumeration is how they were found, not why they hold. And the claim that level
7 holds *exactly* six classes, like the claim that level 8 holds *exactly* sixty-three, is the part
resting on the enumeration being complete; the bound and the minimality do not. None of the four
`opt = 7` classes is balanced, so none can be NP-self-complementary — but the `opt = 8` census found
three that are, so the count of such classes at `n = 5` is now `s₅ ≥ 3`, not zero. Their two lifts
collide, which is Theorem A.5 read backwards, and it is why the closure of the eighty-five seeds at
`n = 6` is 167 classes and not 170.

**Six variables: ten classes outside the closure (2026-11-30).** The 167 above are all lifts, so they
are a floor for `F₆` and not a count. Mohamad Al-Zawahreh suggested a second construction: split one
input of a seed, replacing `x_j` by `x_j ∧ x_new` or `x_j ∨ x_new`. One extra gate builds the split
function from the seed, and fixing `x_new` to its neutral value gives the seed back while removing at
least one gate, so the split raises `opt` by exactly one; the same restriction on formulas shows it
never lowers the gap. Applied to the 85 classes of `F₅` it gives 739 six-variable classes, of which 58 lie outside the
lift closure of `F₅` and have `opt = 8`. A solver-only triage left ten with `gap = 1`; each then got a full chain with every
unsatisfiable leg checked by `drat-trim`: `opt` UNSAT at `k = 1..7` and an 8-gate circuit
re-simulated, a formula UNSAT at `k = 8` and a 9-gate formula re-simulated, and the
at-most-one-shared query UNSAT at `k = 8`. None of the ten has a canalizing literal, so none is a
lift of any function, and an exact NPN canonicaliser finds them pairwise distinct. So **`F₆ ≥ 177`**. The rows are
`verify/f6_nonlift_chain.csv`, the hashes of all ninety proofs `verify/f6_nonlift_proofs_sha256.csv`,
and the solver logs `verify/f6_nonlift_logs/`. The proofs themselves (about 7 GB) are not shipped. The
floor `167 · 2^{n−6}` for `n ≥ 7` stated in the paper is not changed here.

The fifth and sixth arrived on 2026-08-14, from applying the construction behind three of the first four
to **every** n = 4 seed instead of the one it was aimed at: eighteen constructions, each decided in two
stages (does the gap survive; if so, does forcedness). `0x07bc0514` and `0x57fd07bc` came back UNSAT at
`k = 9` with `s VERIFIED` in 3869 s and 3159 s.

**Level 9, sampled rather than exhausted.** Levels 7 and 8 were enumerated completely. Level 9 is too
large for that, so it was sampled by a rule fixed before any solver ran: the three `n = 4` seeds with
`opt(z) = 7`, crossed with all sixteen constructions of the shape that produced the earlier witnesses —
48 objects falling into 26 NPN classes, of which seventeen had no verdict yet and were put through the
legs. Seven died because the gap collapsed to 0, six to a satisfying assignment that was decoded and
re-simulated before the death was accepted, and **four are new**: `0x00034588`, `0x001b3c3c`,
`0x001bc31b`, `0x001bc3c3`. None was left undecided. A second slice over the two seeds with
`opt(z) = 8` reached sixteen classes: two fell outside the level, ten died, and four hit the slice's
budget still undecided. Those four (`0x00187e18`, `0x00192d19`, `0x00192d2d`, `0x001e9b1e`) were decided on
2026-11-14 and **all four are new**: the forced-multi refutation of each was split into 2,400 cubes on two
at-least-one clauses of the encoding, every cube unsatisfiable with a DRAT proof `drat-trim` reports
`VERIFIED`, and the cover checked separately; the `opt` and gap legs carry DRAT proofs too. The consolidated
rows are `verify/fatia_nivel10_cert.csv`; the per-leg records (`verify/cert_fatia_drat_*.csv`) and
the per-cube records (`verify/cubos_fm_*_fm10_cert.csv`, one row per cube) ship beside it, and `VERIFY.md`
shows how to recount the cubes. *Until 2026-11-14 this sentence said the slice "added nothing".* The two that fell outside it, both from the seed
`0x178e`, were then run at level 9 (2026-11-08): `0x00178e17` fails the unit gap (`tree = 11`,
`gap = 2`), and **`0x00187e7e` is new**. All three of its unsatisfiable legs (`opt` at `k = 8`,
the gap formula at `k = 9`, the at-most-one-shared refutation at `k = 9`) carry a DRAT proof that
`drat-trim` reports `VERIFIED`.
Their first pass is `verify/fatia_nivel9_beside178e.csv`; the `ANOMALIA` it prints for `0x00178e17` is
how the producer flags an optimum one below the value its law predicts.

The first four new classes took the count from 74 to 78; until 2026-11-08 their `opt` and `tree` legs
were solver output with no proof attached, and that day they were redone with DRAT proofs. The fifth took
it to 79, the four of level 10 to 83, and two more of level 9 to 85 (2026-11-17: `0x000633aa` and `0x00193535`, from a
second level-9 slice built on seeds of `opt = 8` outside the six `n = 4` classes), each with a proof on every unsatisfiable leg. The slices ship as `verify/fatia_nivel9.csv`,
`verify/fatia_nivel9_beside178e_fila2.csv`, `verify/fatia_nivel10.csv`, `verify/fatia_nivel10_fila2.csv`, `verify/fatia_nivel10_cert.csv`,
`verify/fatia_nivel9_queda8.csv`, `verify/fatia_nivel9_queda8_fila2.csv` and `verify/fatia_nivel9_queda8_cert.csv`, with the candidate pools beside them, so which classes were
considered — not only which survived — can be checked rather than taken on trust.

So the count comes in two tiers, and this bundle keeps them apart instead of averaging them:
**80** classes carry a full `n = 5` DRAT chain on every leg (for four of them the forced-multi leg is
2,400 checked cubes rather than one proof); **85** once the Lift Theorem is accepted for five further
closure classes, which is a proof of a differently shaped kind. *This read 70 / 75 / 79 in three tiers
until 2026-11-14, and 78 / 83 until 2026-11-17.*

**What travels and what does not.** This bundle pins four of the six certificates, with CNF and DRAT
hashes and a regenerator you can run. The two from 2026-08-14 are pinned by CNF hash only
(`b1aa73f8b28408b0`, `36fa40b5b325aa31`): their DRAT proofs are **4.5 GB and 3.9 GB**, too large to ship,
where the largest proof embedded here is 27 MB. Reproducing them means re-running the solver — about an
hour of `kissat` and another of `drat-trim` per class on one core — rather than checking a shipped proof.
We say so rather than let the count imply four hashes cover six classes. The same sweep killed five other candidates by an audited
satisfying assignment, and the split is by **seed**, not by construction: two of the six seeds preserve
forcedness in all three variants and three preserve it in none, including variants where the gap
survives. *Correction of 2026-11-29: this paragraph ended with an open question that treated the outcome as a
function of the seed, and the split above holds only within the three variants of that sweep. Across all
sixteen `beside` constructions per seed, each of the six seeds produces both a member of `F₅` and a
function outside `F₅` (*Forced Multiple Reconvergence at Unit Gap*, v1.0, §6.2.1,
doi:10.5281/zenodo.24408787).*

**On rarity, the honest version:** the random census found one witness in 14,466 sampled truth tables,
and that is a **yield, not a density** — the sampler is deliberately biased toward sparse, low-cost
functions, and the bias favours discovery rather than working against it. Uniform sampling does not
repair the estimate within any budget we could afford: 40 uniform draws produced no confirmed sample in
the region where every known witness lives. `VERIFY.md` carries the measurement and the exact wording.

The core witnesses regenerate from scratch (the first n = 5 non-lift witness, the tenth class found by
random census, and the n = 4 Lift base); a few larger enumerations (the n = 4 census, the n = 6
corroboration) are cited from the full development rather than re-run here — `VERIFY.md` says exactly
which is which. Not an asymptotic or lower-bound result — a structural result and its machine-checked
certificates.
