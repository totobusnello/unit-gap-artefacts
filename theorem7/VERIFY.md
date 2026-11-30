# VERIFY — reproduce and machine-check the results

This is a self-contained guide to independently verify the unit-gap / forced-reconvergence
results in this repository. It relies only on public tools and this repo; every machine-checkable
claim can be **regenerated from scratch and re-checked**, not merely trusted.

**Principle: reproducibility, not blobs.** Some proof files are large (a DRAT proof can be
hundreds of MB), so we do not ship them. Instead we ship the encoder, a one-command regenerator,
and the pinned **CNF SHA** of each instance. A CNF's hash is deterministic from the encoder
(machine-independent); a DRAT's bytes depend on the solver build, so the portable check is
"`drat-trim` reports **VERIFIED**", together with the CNF SHA identifying the instance.

## What is claimed (honest scope)

- Krinkin's Theorem 7 (a unit gap comes from *exactly one* shared gate) is **false**; the opposite
  holds and is *forced*: some functions have **every** size-optimal AIG carrying ≥ 2 reconvergent
  (fan-out ≥ 2) gates. At n = 4 there are exactly six such NPN classes.
- **Closure / Lift Theorem** (machine-checked in Lean, claims 0061, 0075 and 0080, except one prose
  premise, the bridge to the designated-output convention; proof in `proofs/proof_lift_lemma.md`): if `z` is
  forced-multi with gap = 1, so are `z ∧ x_new` and `z ∨ x_new` — hence the family exists for
  every n ≥ 4. Corroborated by DRAT at n = 4, 5, 6.
- **Density**: at n = 5 the family exceeds its own lift closure — witness `f = 0x03de ∧ (¬x₀ ∨ x₄)`
  (`0x03de0154`): non-canalizing, opt = 8, tree = 9 (gap = 1), forced-multi. Counting NPN classes,
  n = 5 has **at least 85** (`F₅ ≥ 85`) — **eleven** lift classes plus **74 non-lifts** — all checked
  pairwise distinct by exhaustive canonicalisation over the full NPN group, in pure Python with no
  solver. So the family is a genuine object, not one small case propagated by a construction.
  *Corrected 2026-08-11:* this said "at least ten" because the counting script generated only the
  AND-lifts while the Lift Theorem covers `z ∧ x` **and** `z ∨ x`. Counting both directions the lift
  closure is 11 classes, not 6 — 6 + 6 with exactly one collision, at the single NP-self-complementary
  class among the six. Found by Kirill Krinkin, reading the artefacts without a solver.
  *Updated 2026-08-22:* four of the ten non-lifts are new, and they are the cheapest members known —
  `0x0001aac9`, `0x0003dcde`, `0x0007a8a7`, `0x000ff3fd`, each with **opt = 7**, against opt ∈ {8, 9}
  for every witness held before. They come from an exhaustive scan of the `opt = 7` level, which is
  complete: no function of **five essential variables** is forced-multi with gap = 1 and opt ≤ 6 (the
  level opt = 5 is excluded by an edge-counting bound, opt = 6 by exhaustion over its 62 400
  candidates), so **the cheapest F-type function of five essential variables costs exactly seven
  gates**. Each of the four carries its own DRAT chain with no ordering argument.
  The essentiality qualifier is load-bearing, not decoration: drop it and the statement is false.
  Padding the n = 4 witness with an inert fifth variable gives `0x03de03de`, a 32-bit truth table that
  is forced-multi with gap = 1 at opt = 6 — certified here on the same chain as the others (opt UNSAT
  k = 1..5 with `drat-trim` VERIFIED, SAT at k = 6 re-simulated, formula-mode tree = 7, and
  at-most-one-shared UNSAT VERIFIED). It is the n = 4 phenomenon wearing a fifth variable, not a new
  five-variable one, which is exactly what the qualifier excludes.
- **The count splits by trust path, and this file states the split rather than averaging it.** Two of
  the four non-lifts — `0x03de0154` and `0x09c50800` — have their forced-multi certificate produced
  **with no symmetry breaking at all** (vetted encoder, `gate_order_b = False`), and those are the two
  whose CNF hashes are pinned in `verify/manifest.csv`. The other two (`0xabfe03de`,
  `0x57df03de`) were certified **through the `gate_order_b` WLOG-ordering** until 2026-08-12, when the
  at-most-one-shared query was re-run for both with the ordering switched off and both closed — UNSAT in
  214 s and 180 s, `drat-trim` `s VERIFIED`, CNFs `39d9bd8db8daeb8b` and `378fa46181ed496b` now pinned.
  Therefore:
  - **all 74 classes need no symmetry-breaking argument** — the eleven lift classes (by the Lift
    Theorem, from the no-SB-certified n = 4 base) plus **all six** pinned non-lifts; the fifth and sixth
    were certified on 2026-08-14 by the systematic `beside` sweep, UNSAT at k = 9 with `s VERIFIED`;
  - **nothing in this bundle rests on the soundness of `gate_order_b`.** The earlier split between
    `F₅ ≥ 13` certified and `F₅ ≥ 15` with the lemma is retired; it was a budget limit read as a limit of
    the method, and the budget was the thing that changed.

  This claim is about **this bundle**, and the distinction is load-bearing rather than pedantic. The six
  `n = 4` classes cited above and all four `n = 5` witnesses carry no-symmetry-breaking certificates — the
  two `n = 4` witnesses at `opt = 8` needed a larger budget to get there (76 s and 404 s) and got it. The
  full `n = 4` census is a different story: 36 of its 48 forced verdicts were decided *with* the ordering,
  all in the `gap ≥ 2` region. *Correction of 2026-11-29: this sentence also said that they cannot be decided
  without the ordering, which was an inference from 60 s caps. Later runs decided all 36 without it; for 32
  the proofs are `drat-trim` VERIFIED (four of them on recheck), and the other four are solver-only UNSAT
  verdicts (*Forced Multiple Reconvergence at Unit Gap*, v1.0, §8.6, doi:10.5281/zenodo.24408787).* So "nothing here rests on the lemma" is
  true of what the headline needs and false of the whole census, and a reader who finds the stronger
  sentence anywhere should treat it as the error it is.

  **Both of those counts are checkable here**, which they were not until 2026-08-12: `verify/atlas_n4.csv`
  now ships — 222 rows, one per NPN class, with `opt`, `tree`, `gap`, canalizing, the forced-multi verdict
  and a `note` recording how each was decided. No solver needed:

```sh
cd theorem7/verify
# F₄ = 6: the gap = 1 classes whose every optimum reconverges twice
awk -F, 'NR>1 && $4==1 && $6==1' atlas_n4.csv | wc -l
# 48 forced verdicts in total, and how many needed the ordering lemma
awk -F, 'NR>1 && $6==1' atlas_n4.csv | wc -l
awk -F, 'NR>1 && $6==1 && $7 ~ /\+sb/' atlas_n4.csv | wc -l
```

  The `note` column is what makes the ordering question auditable: a class decided on the certified path
  reads `sat_tested`, one that needed the lemma reads `sat_tested+sb`. Two classes read
  `sat_tested_nosb_76s` and `sat_tested_nosb_404s` — they exceeded the 60 s budget of the first campaign
  and were re-run without the lemma, which is why the `n = 4` witnesses at `opt = 8` are on the certified
  path. That also means the column records the **method of each certificate, not a uniform stopping
  policy**: the campaign did not have one, so treat the per-`opt` shares as "what closed without the
  lemma", not as a decision rate.

  **What this does not weaken:** the conjecture that the family is only its lift closure needs just
  **one** non-canalizing forced-multi gap-1 function to fall, and `0x03de0154` is one whose forcedness
  is pinned without any ordering argument. The headline — *the family exceeds its own closure* — sits
  entirely on the no-SB path. An earlier version of this file said "at least ten" without any split;
  the correction is dated 2026-08-11 and came from an adversarial audit (review REV-0107). A second
  correction, dated 2026-08-12, retires the split itself: all four non-lifts are now certified without
  the ordering.

One of the four non-lifts, **`0x09c50800`**, is the interesting one: every other witness came from a
directed sweep on one family, while this one fell out of a random census. Existence-by-construction and
existence-by-accident are evidence of different kinds. See *A class nobody aimed at* below.

- **Six variables (added 2026-11-30): `F₆ ≥ 177`.** The lift closure of the 85 classes gives 167 at
  `n = 6`. Ten non-lift classes at `opt = 8`, found by applying Mohamad Al-Zawahreh's split-one-input
  construction to `F₅`, each carry a full chain with every unsatisfiable leg `drat-trim` VERIFIED. See
  *Six variables* below. The floor `167 · 2^{n−6}` for `n ≥ 7` does not change.

This is a structural result in exact circuit synthesis — **not asymptotic, not a lower bound.**

## Setup (a few minutes)

Two binaries on your `PATH`: `kissat` (SAT solver + DRAT) and `drat-trim` (DRAT checker).

```sh
git clone https://github.com/arminbiere/kissat   && ( cd kissat   && ./configure && make )   # -> build/kissat
git clone https://github.com/marijnheule/drat-trim && ( cd drat-trim && make )                # -> drat-trim
# put both on PATH
```

For the pseudo-Boolean layer as well (optional — only needed for the certified-ordering method
paper, not for the results above), `tools/setup-veripb.sh` builds the full toolchain
(VeriPB 3.0 + RoundingSat + drat-trim + kissat).

## Reproduce the headline witness

```sh
python3 verify/reproduce_witness.py           # quick (~seconds): opt lower bound (k=1..7 UNSAT,
                                                     #   drat-trim VERIFIED), opt & tree SAT witnesses
                                                     #   (verify_circuit self-certifying), non-canalizing
python3 verify/reproduce_witness.py --full     # also the forced-multi no-SB certificate
                                                     #   (247 MB DRAT, ~minutes; ZERO symmetry breaking)
python3 verify/reproduce_witness.py 0x03de0154 --tree-chain   # the tree lower bound, leg by leg
```

The third command is the one to run if what you want to check is **`tree ≥ 9`** rather than `opt ≥ 8`. It
re-encodes the fan-out-1 formula chain at `k = 1..8`, hashes each CNF, and compares every leg against the
reference CSV for that witness — so a mismatch names the `k` that diverged instead of failing as a whole.
All four ship: `tree_chain_n5.csv` for the flagship, plus `tree_chain_n5_0x09c50800.csv`,
`tree_chain_n5_0xabfe03de.csv` and `tree_chain_n5_0x57df03de.csv`, and the command picks the one matching
the truth table you pass. This leg is worth isolating because it is **independent of forced-multi**: the
`tree = 9` of these witnesses does not route through the at-most-one-shared certificate, and a reader who
distrusts that encoding can still check it.

The other half of `tree = 9` is the **upper** bound, and it ships as `verify/tree_upper_n5.csv`: for each
witness, the `k = 9` fan-out-1 formula SAT, its CNF hash, the re-simulation verdict against the truth
table, and the recounted per-gate fan-out. Running `reproduce_witness.py <tt>` regenerates it. Both halves
are pinned for all four witnesses in `manifest.csv` — *until 2026-08-12 the upper bound was pinned for
only two of them, so the equality `tree = 9` was asserted for four witnesses on evidence that existed for
two; the missing CNFs were sitting in a gitignored scratch directory. Found by an adversarial review, and
the run that closed it took under three seconds per witness.*

### What ships as a proof, and what you must regenerate — updated 2026-08-11

The bundle now carries the **complete `opt` chain of the flagship witness `0x03de0154`**: CNF **and**
DRAT for every `k = 1..7`, about 35 MB, of which the `k = 7` proof alone is 27.9 MB. That is a
deliberate exception to this file's own "reproducibility, not blobs" principle, declared and dated in
`tools/blob_exceptions.txt`, and it is the only one.

The reason: `opt ≥ 8` **is** the UNSAT at `k = 7`. Without that proof shipped, the refutation of the
lift-closure conjecture is not checkable by a reader who has `drat-trim` but declines to run a SAT
solver — a legitimate reviewer stance, and exactly where Kirill Krinkin stopped when he checked these
artefacts without a solver on 2026-08-11. Every leg was verified on **two machines with independently
built `drat-trim`** (a Linux VPS and a Mac): `s VERIFIED` on both.

So, with `drat-trim` alone and no solver at all:

```sh
cd verify/sample_certs
for k in 1 2 3 4 5 6 7; do drat-trim n5_0x03de0154_opt_k$k.cnf n5_0x03de0154_opt_k$k.drat; done
```

Seven `s VERIFIED` lines give `opt(0x03de0154) ≥ 8`; with the `k = 8` model — a circuit, re-simulated
rather than solved — that closes `opt = 8`.

**What still needs one solver run, and it is one.** The forced-multi certificate: its DRAT runs to
hundreds of megabytes (the sibling witness's is 379 MiB), so it cannot ship and its CNF hash is pinned
instead (`ed3b8350f72f8078`). It regenerates in about 66 s with `kissat --unsat`. Stating the cost beats
leaving a gap for the reader to find.

**That UNSAT no longer carries `tree ≥ 9`, and the correction matters.** This file used to say the
forced-multi UNSAT is "what gives `tree ≥ 9`, hence `tree = 9`" — true of the old route, and the old
route made each witness's `tree` inherit whatever its forcedness leg rested on. Since 2026-08-11 the
lower bound is its own **formula-mode UNSAT chain**, `k = 1..8`, eight legs each `drat-trim` VERIFIED,
with **no reference to forced-multi at all** (`manifest.csv`, leg *tree lower bound … NO forced-multi
dependency*). All four `n = 5` witnesses carry it. So `tree = 9` and forcedness are now two independent
certificates rather than one implying the other, and a reader can reject either without touching the
other.

The second no-symmetry-breaking witness, `0x09c50800`, ships at `k ≤ 4` and regenerates the rest. Its
value is **provenance** — it fell out of a random census rather than a directed sweep — and its chain
has the same shape as the flagship's, so duplicating 30 MB would add bytes, not evidence.

The script prints the SHA of each regenerated CNF; compare against `verify/manifest.csv`
(claim → leg → CNF SHA → verdict). The forced-multi leg's CNF SHA is pinned there
(`ed3b8350f72f8078`) and regenerates byte-identically on any machine.

**Zero-setup spot check** (only `drat-trim` needed). Committed certificates live in
`verify/sample_certs/`: the **full** opt chain `k = 1..7` for the flagship (see above), and
`k ≤ 4` for the other witnesses. One leg, to see the shape:

```sh
drat-trim verify/sample_certs/n5_0x03de0154_opt_k3.cnf \
          verify/sample_certs/n5_0x03de0154_opt_k3.drat   # expect: s VERIFIED
```

## Count the classes (F₅ ≥ 85)

```sh
python3 verify/npn_check_f5.py
```

Pure Python, no solver, seconds to run: canonicalizes every witness over the full n = 5 NPN group (all
7680 transforms) and reports **85** distinct classes — **11** in the lift closure (6 AND-lifts + 6
OR-lifts, exactly one collision) plus the **74** non-lifts. It also asserts *why* there is exactly one
collision: `OR-lift(z) ≅ AND-lift(¬z)` under NPN spends the output negation, so the two lifts of `z`
coincide iff `z` is NP-self-complementary, and exactly one of the six n = 4 classes is. The check fails
loudly if that explanation ever stops holding.

Besides the eleven it builds itself, the counter reads two artefacts that ship beside it: the
exhaustive `opt = 8` census (`verify/k8_forced_multi_certificado.csv`) and the level slices
(`verify/fatia_nivel9.csv`, `verify/fatia_nivel9_beside178e_fila2.csv`, `verify/fatia_nivel10.csv`,
`verify/fatia_nivel10_fila2.csv`, `verify/fatia_nivel10_cert.csv`, `verify/fatia_nivel9_queda8.csv`,
`verify/fatia_nivel9_queda8_fila2.csv`, `verify/fatia_nivel9_queda8_cert.csv`). From the
slices it takes only the rows marked `CLASSE NOVA DE F5`, and it re-canonicalises each one before
accepting it — a row whose stated canonical form disagrees with the group action aborts the run
rather than inflating the count. The `verify/fatia_nivel9_pool.csv`, `verify/fatia_nivel10_pool.csv` and `verify/fatia_nivel9_queda8_pool.csv`
files beside them list the candidates *before* any leg ran, so the slice can be checked for selection
after the fact rather than taken on trust.

**Two slices that added no class (added 2026-11-21).** They ship for the same reason as the pools: a
search that found nothing is part of the evidence about where the family is. Neither changes `F₅ ≥ 85`:
no row in them is marked `CLASSE NOVA DE F5`, so the counter above takes nothing from them.

- `verify/fatia_nivel9_foraF4.csv` (pool `verify/fatia_nivel9_foraF4_pool.csv`): level `opt = 9` built
  from the 58 seeds of `opt = 7` at `n = 4` that lie outside the six classes of `F₄`, 525 classes, none
  new (223 outside the level, 126 whose gap collapsed, 99 not forced-multi with an audited circuit).
  The status `ANOMALIA` on the other 77 rows is a label written before the driver was corrected: for a
  seed with gap ≥ 2 no formula of size `opt + 1` exists by construction, so a formula leg that times out
  or comes back UNSAT there refutes nothing. The argument under "Seeds outside F4" in Section 6.7.1 of
  the paper settles 55 of them; the other 22 were rerun with a cap of 86,400 s
  (`verify/fatia_nivel9_foraF4_gap.csv`), and all 22 have gap ≥ 2 (formula at `k = 10` UNSAT, solver
  verdict without DRAT, since it removes classes and adds none). The result holds for these seeds and
  this sampled level only.
- `verify/fatia_nivel10_queda9.csv` (pool `verify/fatia_nivel10_queda9_pool.csv`): level `opt = 10`
  from the seeds it had not yet run: six of `opt = 9` at `n = 4` (one step up) and the two forced-multi
  seeds of `opt = 8` outside `F₄` with gap 2 (`0x036d`, `0x16bc`, two steps up); 81 classes, none new
  so far. 35 are dead (34 not forced-multi, 1 with its
  gap collapsed) and 7 outside the level; **39 are still open**: 18 undecided at a cap of 36,000 s and
  21 whose formula leg timed out at 10,800 s. A second leg for the 18 is running, so this slice does
  not yet close the level for these seeds. `verify/fatia_nivel10_queda9ctl_controle.csv` and its pool
  are the end-to-end control run before the batch: two classes of known verdict, decided again.

**Per-leg and per-cube records (added 2026-11-14).** The consolidated rows above carry only a 16-digit
prefix of each proof's SHA-256. The records they were built from ship beside them:
`verify/cert_fatia_drat_<class>_{opt,gap}<k>.csv` for the `opt` and gap legs of the ten slice classes
(full proof SHA-256, CNF hash, `drat-trim` line and times), `verify/cert187e7e_drat_{opt8,gap9,fm9}.csv`
for `0x00187e7e`, and `verify/cubos_fm_<class>_fm10_cert.csv` for the four classes of level 10, one row per
cube of the split forced-multi refutation, plus the 41 split nodes and, in two of the files, rows
marked `REUSO` that the recount below ignores. To recount the cubes without trusting
the consolidated row:

```sh
for f in verify/cubos_fm_0x*_fm10_cert.csv; do
  awk -F, '$5=="UNSAT" && $8=="s VERIFIED" && !($3 in s) {s[$3]; split($3,c,"_"); n++; a[c[1]]; b[c[2]]}
           END {na=0; nb=0; for (x in a) na++; for (y in b) nb++; print FILENAME, n, na "x" nb}' "$f"
done                                                   # expect: 2400 40x60 for each of the four
```

Every cube is a pair of literals, one from each of two at-least-one clauses of the encoding (variables
321–360 and 361–420); 2,400 distinct verified pairs out of a 40 × 60 product is the whole product. That
the two clauses occur in the base CNF, whose 16-digit hash is the `base_sha16` column, is checked when the
base CNF is regenerated; the proofs themselves (1.1 to 1.6 TB per class) were deleted after checking.

**The count is a file, not a line of output.** The run writes `verify/f5_classes.csv` — one row per
object with its canonical form — so you can recount it without trusting the summary, or us:

```sh
tail -n +2 verify/f5_classes.csv | cut -d, -f5 | sort -u | wc -l                      # 85
tail -n +2 verify/f5_classes.csv | grep -v non-lift | cut -d, -f5 | sort -u | wc -l   # 11 in the closure
awk -F, 'NR>1 && $6==2 {print $1}' verify/f5_classes.csv                              # the colliding pair
```

That file appears only if the run passes its own gate: the row count must match the eighty-six objects (one class has two members) and
the number of distinct canonical forms must equal the count printed, or the final filename is never
written (`verify/artifact_io.py`). An interrupted or inconsistent run leaves a `.partial` you can inspect
and nothing that looks like a result, so the number above is either right or absent — never silently
short. We adopted that discipline after four artefacts in one day turned out to be prefixes or stale
copies wearing a finished file's name.

The counter this bundle ships supersedes an earlier one: it lifted only by AND and therefore reported 10.

This script establishes **distinctness**, which is solver-free and therefore the cheapest part to
trust. It does **not** establish that each of the eighty-five is forced-multi; that comes per witness
from the certificates. As of 2026-11-17 **eighty** of the eighty-five carry a full chain of their
own at `n = 5`, all on the no-SB path. The decomposition is worth writing out, because two
different sets here have size 63. The `opt = 8` census is 63 classes, of which six are lift classes
and 57 are non-lifts. The family has 74 non-lifts in total: those 57, plus six certified earlier —
four at `opt = 7` and two at `opt = 9` — plus the five of level 9 (§6.7.1 of the paper: the four of the
sampled slice and `0x00187e7e`) and the four of level 10 (§6.7.2, whose forced-multi leg is 2,400
checked cubes per class), plus the two of the second level-9 slice (§6.7.3, `0x000633aa` and
`0x00193535`, seeds outside the six `n = 4` classes; their forced-multi leg is one DRAT proof each). All 74 carry a full `n = 5` chain, and with the six lift classes the
census re-derived that makes **80**. The other five are lift classes that reach `n = 5` through the Lift
theorem applied to a certified `n = 4` base — a proof, but a differently-shaped one. So a reader who
accepts only plain DRAT on every leg gets `F₅ ≥ 80`, and the full `F₅ ≥ 85` needs the Lift theorem as
well. Until 2026-11-08 the four classes of the slice had solver-only `opt` and `tree` legs and the paper
kept them as a third tier (69 / 74 / 78 when this paragraph was first written, 70 / 75 / 79 that morning);
their eight legs were redone with DRAT proofs that day (`cert_fatia_drat_*.csv`). The counts were
74 / 79 from then until 2026-11-14, and 78 / 83 until 2026-11-17.
Note what does *not* travel, and why. The census `.drat` files were **deleted** after `drat-trim`
verified them and their SHA-256 was recorded: each regenerates from its CNF in roughly 200 s, so
storing them bought nothing. `manifest.csv` pins the hashes, which is what makes a regenerated proof
comparable rather than merely re-run.

### The `path` column, and how to check it rather than believe it

Since 2026-08-13 every row of `manifest.csv` carries a **`path`** column with one of three values, so that
"no symmetry breaking anywhere" is a field you can filter instead of a sentence you have to trust:

| value | meaning |
|---|---|
| `no-sb` | the instance was built on the encoder's default path — no gate-ordering symmetry break, no relaxation |
| `sb` | the certificate needed the WLOG gate-ordering. **No row currently carries this.** |
| `n/a` | the leg uses no solver at all, so there is no symmetry breaking to use or avoid |

Today that reads **45 `no-sb`, 0 `sb`, 3 `n/a`** across 48 legs. The three `n/a` are the two
`non-canalizing` legs (a constant-cofactor test) and the `F₅` count (exhaustive NPN canonicalisation) —
they are deliberately **not** labelled `no-sb`, because calling a solver-free leg "certified without
symmetry breaking" would inflate that count with legs no solver ever touched.

The values are **derived, not typed**: `tools/manifest_path.py` maps each leg to a rule that points at the
evidence in the generator's source (`reproduce_witness.py` builds every instance as
`AIGEncoder(N, k, TT[, formula=True])` with no `gate_order_b` and no `relax`; the forced-multi leg calls
`build_amo_shared(..., gate_order_b=False, n=N)` explicitly). A leg matching no rule aborts the tool rather
than receiving a default — a `no-sb` assigned by convenience would be worse than the missing column it
replaced. `tools/wall_n5.py` then checks the column against the prose already in the `leg` field and
reports a **conflict** if they disagree, because two sources for one fact with nobody comparing them is
how the old convention survived unexamined.

## Six variables (F₆ ≥ 177), added 2026-11-30

Until this date the only count at `n = 6` was the lift closure of the 85 classes of `F₅`: 170 lifts,
which collapse to 167 NPN classes. Ten classes outside that closure now add to it.

**Where they come from.** Mohamad Al-Zawahreh suggested splitting one input of a seed: replace `x_j`
by `x_j ∧ x_new` or by `x_j ∨ x_new`. One extra gate builds the result from the seed, and fixing
`x_new` to its neutral value returns the seed while removing at least one gate, so `opt` rises by
exactly one and the gap cannot fall. Applied to every input of every class of `F₅`, the split gives
739 NPN classes on six essential variables. At `opt = 8 = n + 2`, the lowest level the split can
reach from `F₅`, there are 60: two are lifts of `F₅` classes, and 58 lie outside the lift closure of `F₅` (sixteen of
those 58 are lifts of functions that are not F-type). A solver-only triage (no proofs) found
the at-most-one-shared query UNSAT at `k = 8` for all 58 and a 9-gate formula for ten of them; the
other 48 have gap at least 2 by those same unproved runs, and are not counted. The ten were then put through the full chain with proofs.

**The chain.** For each of the ten, `encoder/n5_forced_test.py <tt> 8 6` (the same script as at
`n = 5`, with the arity passed explicitly) runs: `opt` UNSAT at `k = 1..7`, with an 8-gate circuit
decoded and re-simulated; formula UNSAT at `k = 8`, with a 9-gate formula decoded and re-simulated;
and the at-most-one-shared query UNSAT at `k = 8`, built with no gate-ordering symmetry break. All
ninety unsatisfiable legs are `drat-trim` `s VERIFIED`. So each class has `opt = 8`, `tree = 9`, unit
gap, and is forced-multi, with no lemma used.

| file | what it holds |
|---|---|
| `verify/f6_nonlift_chain.csv` | one row per class: canonical form, the seed in `F₅` and the split that produced it, the three legs, and the SHA-256 of the forced-multi CNF and proof |
| `verify/f6_nonlift_proofs_sha256.csv` | 90 rows, one per unsatisfiable leg: CNF and DRAT SHA-256, proof size, `drat-trim` result |
| `verify/f6_nonlift_logs/<class>.txt` | the solver log of each chain |
| `verify/npn_check_f6.py` | the solver-free part, below |

```sh
cd theorem7/verify
python3 npn_check_f6.py        # about 10 s; last line RESULT=TEN_DISTINCT_NONLIFT
# regenerate one chain and compare its hashes with f6_nonlift_proofs_sha256.csv:
cd ../encoder && python3 n5_forced_test.py 0x000006660fff0333 8 6
```

`npn_check_f6.py` checks, with no solver, that the ten are pairwise distinct under an exact NPN
canonicaliser over the whole group of order 92 160 (with a control and a violator run first), that each
depends on all six variables, that none has a canalizing literal, and that each example truth table is
the stated split of its seed. Every lift has a canalizing literal and that property is NPN-invariant,
so none of the ten is in the closure, and `F₆ ≥ 167 + 10 = 177`. None of the ten is balanced
(weights 11 to 35 of 64), so none is NP-self-complementary.

**What this does not establish.** It is a floor, not a census of `n = 6`. The proofs total about 7 GB
and are not shipped; they are pinned by hash and regenerate from the script. The floor
`F_n ≥ 167 · 2^{n−6}` for `n ≥ 7` is the one stated in the paper; this record does not change it.

## A class nobody aimed at

The tenth witness is **`0x09c50800`**. Reproduce it through the same script:

```sh
python3 verify/reproduce_witness.py 0x09c50800          # opt-LB + witnesses + non-canalizing
python3 verify/reproduce_witness.py 0x09c50800 --full   # + forced-multi no-SB (~400 MB DRAT)
```

Same legs, same trust path, no symmetry breaking anywhere: opt = 8 (UNSAT k = 1..7 with DRAT, plus a
k = 8 SAT witness `verify_circuit` confirms), tree = 9 (fan-out-1 formula at k = 9 whose per-gate
fan-out is counted, not assumed), forced-multi (at-most-one-shared UNSAT at k = 8, `drat-trim`
VERIFIED), non-canalizing. Its CNF SHAs are pinned in `verify/manifest.csv` alongside the
established witness.

What makes it worth its own section: every earlier witness came from a **directed sweep** on the
`0x03de` family — we knew where to look — while this one fell out of a **random census** of 14,466
truth tables, with no such knowledge. Existence-by-construction and existence-by-accident are
evidence of different kinds, and the family having both is what this witness contributes. The
count going 9 → 10 is the less interesting half.

**One in 14,466 is a yield, not a density — and the distinction is not pedantic here.** The census
sampler is *deliberately* biased toward sparse truth tables, so it over-represents low `opt`. Reading
a biased sampling rate as a density is a documented error (Ghosh & Kadelka, arXiv:2606.05196: the
parameterisation-to-function map is many-to-one, so parameter-uniform sampling is not
function-uniform).

The obvious fix — sample uniformly instead — runs into an obstruction we can state exactly, so it is
worth separating **what was measured** from **what it suggests**.

**Measured.** Of 40 uniformly random n = 5 truth tables
(`verify/density_uniform_w0*.csv`, kissat, cap 90 s per k, 76 min of CPU):
**39 did not resolve `opt` within the cap** and 1 resolved to `opt > 8`. So **zero of 40 were confirmed
to lie in `opt ≤ 8`** — the range holding every known witness (`opt ∈ 6..8`).

**Not measured, and stated as inference.** The 39 are *undecided*, not proved to exceed 8: a larger cap
or a different solver could settle some of them. So this is not a proof that the typical uniform
function has high `opt`, and "uniform sampling cannot work" would overstate it. What the numbers do
support is narrower and still decisive for the method: **under this encoder and this cap, uniform
sampling produced no usable sample in the conditioning event at all** — so a conditional density on
`opt ≤ 8` cannot be estimated this way, whatever the true distribution is. The reading we favour, and
label as a reading, is that the family sits in the tractable tail of the `opt` distribution; that would
explain why a low-`opt`-biased sampler found one, and it is a hypothesis this measurement motivates
rather than establishes.

So what is claimed here is **reachability without construction**, which the witness proves, and an
**observed yield under a declared sampler**. Not a density, and not an extrapolation to exact F₅.

## The proofs (self-contained, English)

- `proofs/proof_lift_lemma.md` — the Lift Theorem (restriction / gate-elimination).
- `proofs/unit_gap_synthesis.md` — the full synthesis (Theorem 7 refutation → positive
  structure → density), with the honest scope.
- `proofs/technote_thm7_refutation.md`, `technote_z_generalization.md`,
  `technote_npn4_gap_closure.md`, `technote_unitgap_basedep.md` — the supporting technotes.
- `formal/README.md` — the four Lean 4 files behind the machine-checked statements (the
  `0x03de` witness, Krinkin's Theorem 3, Theorem 5.2), how to build them, and what each one trusts
  beyond the kernel.


## The encoder (what the CNFs mean)

- `encoder/aig_exact.py` — the AIG exact-synthesis SAT encoder
  (2-input AND gates, free edge/output inversions; `formula=True` = fan-out-1 formula mode) plus an
  independent `verify_circuit` (simulates a decoded circuit against the full truth table — this is
  what makes every SAT witness self-certifying, per the encoder-vs-CNF caveat).
- `encoder/n5_forced_test.py` — `build_amo_shared` (the at-most-one-shared
  "forced multiple reconvergence" encoding), used with **no symmetry breaking** on the trusted path.

## Trust boundary

The trusted path uses **no symmetry breaking**: the forced-multi certificate above is plain DRAT
over the vetted encoder, `drat-trim`-verified. (A faster gate-ordering variant exists for
convenience runs; it is a WLOG-ordering, not on the trusted path, and its machine-certified
dominance version is future work.) Each SAT witness is confirmed by `verify_circuit` independently
of the SAT solver, so the encoder→CNF translation is checked semantically, not assumed.

Two limits of `verify_circuit` worth stating, because both were live gaps until an external review
pointed them out:

- It re-simulates the truth table and **nothing else**. For a *formula* witness that is not enough —
  fan-out-1 is the whole point of the `tree` leg, and it comes from the encoding, not from the
  simulation. The tree leg therefore now decodes the model and **counts fan-out per gate**.
- A `drat-trim` run is only evidence when its status line reads exactly `s VERIFIED`. The string
  `s NOT VERIFIED` contains `VERIFIED`, so a substring test passes a *failed* proof. Check the
  status line and the exit code, never a substring.

  If you script that check, note that `drat-trim` writes its progress using **carriage returns**, so
  `s VERIFIED` does not begin a physical line: `grep -E "^s "` finds nothing, while
  `grep "s VERIFIED"` works. In Python, `text=True` plus `splitlines()` handles it; on raw bytes you
  must split on `\r` as well as `\n`.

**Superseded 2026-08-11, and left here because the argument is still worth knowing.** This section used
to say that the one step in the chain which is an argument rather than a certificate is the **lower** bound
`tree ≥ opt + 1`, reasoning: forced-multi means every size-optimal circuit has ≥ 2 reconvergent gates; a
fan-out-1 formula has none; so no fan-out-1 formula of size `opt` exists; so `tree > opt`. That step relies
on a size-`opt` formula being a *model of the circuit-mode CNF*, which holds because such a formula is
necessarily dedup-free and dead-gate-free — either defect would prune it below `opt`, contradicting the
certified `opt`. Three independent reviewers, one per model family, checked it against the actual clauses
and each confirmed it.

It is no longer the route the result takes. The lower bound is now a **formula-mode UNSAT chain**,
`k = 1..opt`, one DRAT proof per leg, `drat-trim` VERIFIED on every one, with no reference to forced-multi —
and the upper bound is the `k = opt + 1` formula witness pinned in `verify/tree_upper_n5.csv`, re-simulated
against the truth table with per-gate fan-out recounted. Both halves ship for all four `n = 5` witnesses.
So `tree` and forcedness are two independent certificates rather than one implying the other, and this
paragraph's argument is a fallback, not the load-bearing step. *The contradiction of presenting both as
current was found by an adversarial review on 2026-08-12: the corrected version was written near the top of this file and
this passage was left as it stood — the same failure-to-propagate the file's own numbers gate exists to
catch.*
