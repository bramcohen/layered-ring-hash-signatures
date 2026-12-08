# Towards a certified coverage bound for the ring

Status in December 2026. This file describes an upper bound on the ring's coverage
probability that is built to be provable, how it compares with the approximate count of the
paper (`ring_exact.py`), which parts are machine-checked in Lean, and what is still missing
before it is a certificate.

**It is not a certificate yet.** The bound is computed in floating point by `ring_bound.py`.
Its derivation rests on eight steps. Four of them have their core lemma proved in Lean, three
have a written argument only, and one (C) is a sketch. Nothing connects the Lean lemmas to the
numerical computation, and there is no reduction from the forward-computation model to the
random-oracle model. The derivation has been checked against direct sampling on small rings
and against exact replay at one signature; that is evidence, not proof.

## What is bounded

`C(q)`: the probability that a uniformly random target is covered by `q` independent uniformly
random signatures under the same bottom key, in the forward-computation model. The model is
written out in `lean/RingCert/Model.lean` (`Known`, `Covered`). The top-tree
condition is relaxed there to its lowest level, which only makes covering easier.

## The bound in one paragraph

A signature on the target's route is treated exactly: it follows with probability 1/2 per
layer, independently, with a uniform fixed-sum depth pattern per block. That part is the same
transfer-matrix computation as in the paper. Everything a signature *off* the route can do
is charged by a union bound: its expected number of occurrences, with no credit for the events
that did not happen. The paper's count assumes off-route signatures are uniform and independent
at every layer. The bound replaces that assumption by two facts about the halving offsets: a
signature that has acted on the route cannot act on it again for `G1 - 1` layers, and after
that its chance of being at a given node is at most a small multiple of `1/m`.

## Steps

| Step | Statement | Status |
| --- | --- | --- |
| S | Fixed-sum rule: a pattern coordinatewise below another with the same sum equals it. | Lean: `pattern_eq_of_le_of_sum_eq` |
| P | A uniform signature is at a given node of a given layer with probability exactly `1/m`. | Lean: `card_at_node` |
| N | No early return. After leaving the route (or helping from beside it) a signature is `κ·2^G` final offsets away, `κ ≤ 2`; it is not within one offset again while `(κ+1)·2^G ≤ m`. | Lean: `no_early_return`, `no_early_return_zmod`, and `leave_distance` for the starting position after leaving. The general step from the model to "`κ·2^G` offsets away, moving by `ε·2^k`" is a written argument. |
| R | Late return. Over `L` layers the `2^L` branch patterns put a signature at distinct integer distances, so at most `⌈2^L/m⌉` land on one node: chance at most `m·⌈2^L/m⌉/2^L` times `1/m`. | Lean: `signed_bits_injective` (distinctness). The counting step and the worst case over the target's bits are written arguments. |
| U | Union bound over which signatures do what, with product weights because signatures are independent, and distinct signatures for distinct events within a block. | Written argument. |
| W | Overflow. With more than `K` signatures on the route, waiving the depth rule for the rest of the block dominates the true process. | Written argument (monotonicity: `Covered.mono` in Lean). |
| T | Top. A signature starting at the neighbouring leaf is one offset from the route at layer 0; it frees that layer (1/2) or joins (1/4). | Written argument. |
| C | A sibling computable from its two children with nobody passing through it needs two signatures beside it at the next layer. The one next to the route then frees the following layer (1/2), joins there (1/4) or does nothing (1/4). Deeper witnesses need one more signature per layer, at most four shapes per layer, next to the route with chance 1/2. | Sketch. The shape count and the follow-up probabilities are not proved. |

`K = 3` signatures are tracked on the route. There is no truncation: states beyond that are
bounded by W, not dropped.

## Returning signatures

This is where the bound differs most from the count.

- The count treats a signature that has left the route as an ordinary off-route signature at
  the very next layer. That overstates the forger's chance: such a signature provably cannot
  come back for `G1 - 1` layers (8 layers at width 1019, 12 at width 16381).
- When it can come back, its chance is not `1/m` but up to `3.98/m` at the first possible gap,
  `1.99/m` for the next two, then `1.49`, `1.24`, `1.12`, ... times `1/m`.
- The bound tracks, per block, where signatures stopped acting (first layer, middle, last
  layer) and ages them by whole blocks. For each age, class and group of layers it uses the
  largest weight among the gaps that combination allows. Some returns it allows are still
  impossible; allowing them only raises the bound.
- Within a block, outside events are charged to different signatures, and nobody is counted
  both on the route and off it. Without that, one real signature can stand in for a pair over
  a long route; an early version of the code made exactly that mistake.

## Validation

On instances small enough to sample, the bound must come out below the sampled security in
bits (it bounds the probability from above), and it does. One chain per node, halving offsets.

| Instance (m, layers; chain, block, sum) | Signatures | Bound | Count | Sampled |
| --- | --- | --- | --- | --- |
| 509, 11; 4, 6, 6 | 2 | 35.33 | 35.35 | 35.43 |
| 509, 11; 4, 6, 6 | 8 | 30.05 | 30.26 | 30.36 |
| 509, 11; 4, 6, 6 | 24 | 24.33 | 25.09 | 25.16 |
| 509, 17; 4, 6, 6 | 4 | 45.70 | 46.23 | 46.58 |
| 509, 17; 4, 6, 6 | 8 | 41.93 | 42.65 | 42.88 |
| 509, 17; 4, 6, 6 | 16 | 37.37 | 38.47 | 38.67 |
| 1019, 14; 6, 5, 12 | 4 | 46.93 | 46.88 | 46.97 |
| 1019, 14; 6, 5, 12 | 8 | 43.54 | 43.65 | 43.80 |
| 1019, 14; 6, 5, 12 | 16 | 39.72 | 40.05 | 40.14 |
| 1019, 19; 6, 5, 12 | 8 | 55.50 | 55.83 | 56.8 (noisy) |

Security in bits. The last four rows use the 1x depth code on a shortened ring. The bound is
below the sampled value in every row, as it must be, by 0.04 to 1.3 bits. The count is also
below the sampled value here, but nothing guarantees that.

## Results for the paper's parameter sets

**1x set** (width 1019, 44 layers, 6-step chains, blocks of 5, sum 12, mean 8 signatures per
key). Security in bits against a target after `q` signatures on the same bottom key:

| q | Bound, tightened | Bound, first version | Count (3 tracked) | No-return variant |
| --- | --- | --- | --- | --- |
| 1 | 145.94 | 145.94 | 145.93 | 145.94 |
| 2 | 129.77 | 129.47 | 129.50 | 131.45 |
| 3 | 125.25 | 124.56 | 126.11 | 128.35 |
| 4 | 122.61 | 121.83 | 123.58 | 125.97 |
| 5 | 120.55 | 119.68 | 121.50 | 123.96 |
| 6 | 118.76 | 117.81 | 119.71 | 122.18 |
| 7 | 117.16 | 116.19 | 118.13 | 120.58 |
| 8 | 115.69 | 114.70 | 116.70 | 119.11 |
| 9 | 114.33 | 113.33 | 115.40 | 117.75 |
| 10 | 113.07 | 112.06 | 114.20 | 116.49 |
| 11 | - | 110.87 | 113.08 | 115.30 |
| 12 | 110.53 | 109.75 | 112.03 | 114.17 |
| 13 | - | 108.70 | 111.04 | 113.11 |
| 14 | - | 107.69 | 110.10 | 112.09 |
| 15 | - | 106.72 | 109.21 | 111.01 |
| 16 | - | 105.78 | 108.36 | 109.96 |
| 17 | - | 104.88 | 107.55 | 108.89 |
| 18 | - | 103.99 | 106.77 | 107.79 |
| 19 | - | 103.12 | 106.02 | 106.66 |
| 20 | - | 102.25 | 105.30 | 105.51 |
| 21 | - | 101.38 | 104.60 | - |
| 22 | - | 100.49 | 103.93 | - |
| 23 | - | 99.59 | 103.28 | - |
| 24 | - | 98.67 | 102.64 | - |

- **Two versions of the bound.** The first ages used signatures by whole blocks. The tightened
  one also records where in its block each signature stopped acting (first layer, middle,
  last layer) and sets the return weight per age, class and layer group from the exact range
  of gaps that combination allows, zero where every gap is too short. Both are bounds; the
  tightened one is about one bit better wherever it has been computed.
- **Against the count.** The tightened bound equals or beats the count at one and two
  signatures and is about one bit below it from three to twelve. The first version is 1.5 to
  4 bits below.
- **The no-return variant** is the same computation with returning signatures forbidden. It
  is not a bound. It sits above the count up to about 20 signatures: the count gives the
  forger more than the truth by treating a departed signature as fresh at once.
- **Averaged over the number of signatures per key**, counting keys with at most 24
  signatures and using for each `q` the strongest bound computed at any `q' >= q`:
  110.52 bits with the tightened values, 110.43 with the first version alone, 112.98 for the
  count. The tightening barely moves the average because the average is carried by keys with
  about 10 to 22 signatures, and the tightened bound has only been computed up to 12.
- **Cost.** The tightened bound took 26 minutes at 6 signatures, 100 minutes at 8, 3.4 hours
  at 10 and 12.4 hours at 12 (with a coarser merge threshold). Runs for 14 and 16 signatures
  had not finished after 11 hours when this was written.
- **Not covered.** Keys with more than 24 signatures have probability 2^-19.7 and neither
  version has been computed for them.

What this means for the parameter set: the paper's 1x figure with three tracked signatures is
113.06 bits before the retry rule, and it keeps one bit of margin. A certified bound near
110.5 bits would need about 17.5 bits from the retry rule with no margin, against 15.9 now,
which puts signing at about 1.07 times the draft. If the tightened bound's one-bit gain
carried through to 24 signatures the figure would be about 111.4 bits; that is an estimate.

**8x set** (width 16381, mean 128 signatures per key): not computed. The same code applies,
but its running time grows too fast with the number of signatures per key.

## Where the remaining slack is

At 8 signatures the tightened bound gives 115.7 bits, the count 116.7 and the no-return
variant 119.1.

- **Returns** still account for the 3.4 bits between the bound and the no-return variant.
  A probe that pretended every signature stops in the last layer of its block gave 117.0, so
  finishing position explains up to 2 bits, of which the three classes capture about half.
- **Finer classes** (the exact finishing layer, and the exact layer of each later event)
  would close more of it, but the number of bookkeeping states already makes 12 signatures a
  half-day computation. A different organisation of the computation is needed before finer
  classes are affordable; I do not have one.
- **A first-return split**, which I proposed earlier, turned out not to help much: paths in
  the bound usually contain several returns, so making only the first exact recovers about
  one factor among several.
- **C events** (a sibling computable from its children) cost 0.2 bits at 8 signatures.

## What a certificate still needs

1. **Lemma C in full**: the count of witness shapes for a computable sibling, and that their
   signatures are distinct.
2. **The model-to-arithmetic step of N and R**: that after each kind of action the distance
   to the route is `κ·2^G` offsets with the stated `κ`, formalized against `Model.lean`.
3. **The union bound U** as a theorem about `Covered`: every covered (target, history) pair
   has at least one explanation that the transfer matrix counts.
4. **Exact arithmetic**: the block tables as rationals and the final sum checked in Lean
   (they depend only on the depth code, so one table serves every `q` and `m`).
5. **Model**: a reduction from forgery in the random-oracle model to coverage, with the
   retry rule, which this note does not address at all.

## Files

- `ring_bound.py`: the bound. `coverage_bound(m, D, c, g, E, q)` returns it. The block
  tables are built on first use and cached in `bound_table_*.pkl` (hundreds of megabytes,
  not in the repository). The first-version grid took a few hours on 18 cores; the tightened
  points took up to half a day each.
- `results/ring_bound_1x_summary.txt`: the table above and the averages.
  `results/ring_bound_1x*.txt`: the raw runs (`_v7` files are the tightened bound). `results/ring_bound_samples.txt`: sampling used
  in the validation table.
- `lean/`: Lean 4 project (Mathlib). `RingCert/Basic.lean` has S, N, R; `RingCert/Model.lean`
  has the model, P, the leaving step and monotonicity. `lake exe cache get && lake build`
  checks them; `lake env lean Audit.lean` prints the axioms used (only `propext`,
  `Classical.choice`, `Quot.sound`). There is no `sorry`.
