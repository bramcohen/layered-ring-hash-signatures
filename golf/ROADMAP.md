# Towards a submission: what the leader's proof needs from a few-time signature

Notes from 7 December 2026, against `Layr-Labs/shrincs.golf` at `c4066d2` (record still
`S = 2824`; the latest accepted entry only reduced program bytes to `A = 17140`).

## What the security theorem consumes

The leading entry's proof has an abstract game layer, generic in the digest type and in a
predicate `covered` (`Bgs4/Ext2899`, about 7,700 lines). It gives

    Pr[forgery] <= Q * B + small terms,     B >= E_t[ max(c, a * cov(t)) ]

- `t`: the 2^40 signed digests; `cov(t)`: chance a fresh digest is covered at its position.
- `c = 0.9697 * 2^-127`: an ordinary query (second preimage on a node of 132 * 2^120 values).
- `a = 1 / 128,841`: the message-hash gate.
- The leader bounds `E max(c, a cov) <= c + a^2 E[cov_lo^2] / (4c) + a E[cov_hi]`, which is
  why it certifies a second moment (two fresh digests both covered): the plain bound
  `c + a * E[cov]` would cost 0.136 units of 2^-127 against the 0.030 left after `c`.
- A crude full second moment `E[cov^2] <= 2^-160` or so is also needed for an early-hit term.

## The ring cannot use the second-moment route

`treetop_pair.py` samples `rho = E[N^2] / E[N]^2` (N = covered targets) on shortened tree-top
rings with the 50-value set's width and depth code (`../results/golf_treetop_pair.txt`):

| Signatures | 2 blocks | 3 blocks |
| --- | --- | --- |
| 2 | 2^10.9 | 2^15.9 |
| 4 | 2^8.4 | 2^13.9 |
| 8 | 2^6.5 | 2^11.5 |
| 16 | 2^4.4 | 2^8.6 |

`rho` grows by about 2^5 per block, so at the full 9 blocks it is far beyond the leader's
5.5. The ring's coverage is carried by rare sets of signatures that cover very many targets
at once, so an adversary who sees the signatures gains almost the whole mean. The ring has
to pay the linear term `a * E[cov]`.

## What that costs

Room for `a * E[cov]` has to come out of `c`, by enlarging the node-value set (radix above
132). With about 170 node values, radix `r` costs `170 * log2(r / 132)` bits of signature.

| Certified mean coverage, bits | `a * E[cov]`, units of 2^-127 | Extra bytes | Size with 50 ring values |
| --- | --- | --- | --- |
| 114.7 (best estimate of the truth) | 0.039 | 1 | about 2,809 |
| 113.7 | 0.079 | 2 | about 2,810 |
| 112.7 | 0.157 | 5 | about 2,813 |
| 111.7 | 0.31 | 11 | about 2,819 |
| 110.7 | 0.63 | 30 | no lead |

So a certified first-moment bound within about 3 bits of the truth is enough to lead, and no
fine second-moment certificate is needed. A crude one (30 bits of room) still is.
These byte figures are arithmetic on the leader's constants, not a worked design.

## Pieces of a submission, in order of risk

1. **A provable coverage bound for the tree-top ring at 111.7 bits or better**, in a form the
   Lean kernel can replay (fixed-point naturals with upward rounding, sharded
   `decide +kernel`, as the leader does). `ring_bound.py` is the starting point; it is float,
   takes hours, covers the plain ring only, and steps C, U, W, T are unproved.
2. **The model reduction**: `covered` for the ring as a monotone predicate, the proof that a
   forgery implies coverage, and the crude second moment.
3. **Scheme and codec changes**: there is no few-time-signature interface in the leader's
   proof. BGS is hard-wired through `Scheme.lean`, `Sec*`, `Budget*` and 56 of the 105
   machine-code files (about 39,000 of 68,000 lines).
4. **New RV64IM images** for sign and verify (raw instruction words, proved by symbolic
   execution to refine the spec), and the budget proofs for the ring's compression counts.

The repository is Apache-2.0 and accepted entries are in practice incremental edits of the
previous one. Nothing in the rules addresses reuse either way.

## Step 1 progress: a provable-style bound for the tree-top ring

`treetop_bound.py` adapts `ring_bound.py` (see `../BOUND.md`) to the tree top. Its docstring
lists what changes: the plain layers give an exact binomial, the tree block is tracked exactly
with one relaxation, nobody is uniform over the ring so an unused signature weighs
`ceil(2^i / m) / 2^i` at layer `i`, and signatures that left in the tree are returners.
`ring_bound.coverage_bound` gained the hooks `init`, `fresh` and `simple` for this.
It is floating point and its steps are unproved, as before.

**Against exact sampling** on shortened rings (width 1693, 5 plain layers, code 7/5/14, two
tracked): the bound is below the sampled security in every case, as it must be, by 0.7 to 1.8
bits at two blocks and up to 2.6 at three. Two tracked signatures are too loose at full size
(110.4 bits at 8 signatures against an estimated truth of 114.2).

**Three tracked, full size** (50-value set), `simple` bookkeeping:

| Signatures | Bound | Best estimate of the truth | Count, three tracked |
| --- | --- | --- | --- |
| 2 | 125.81 | 125.2 | 125.27 |
| 3 | 122.2 | 122.4 | 122.42 |
| 4 | 120.03 | 120.2 | 120.30 |
| 6 | 116.29 | 116.8 | 117.04 |
| 8 | 113.36 | 114.2 | 114.49 |
| 9 | 112.09 | 113.0 | |

"Best estimate" is the three-tracked count minus the gap measured against sampling. The bound
runs about 0.1 bit per signature below it. If that holds to 24 signatures the average at the
leader's load is about 113.6 bits (112.6 if the gap doubles beyond 8), against 114.7 for the
estimate: a size of about 2,810 to 2,813 bytes by the table above.

- `simple` forgets finishing coordinates and returns signatures older than three blocks to
  the unused pool at a slightly raised weight. It is tighter than the full bookkeeping here
  (the catch-all for capped counters no longer holds old signatures at the largest weight)
  and about 30 times faster: 45 s at 9 signatures instead of roughly half an hour.
- Pruning light states into the catch-all is fast but loses 2 to 4 bits even at 0.1% of the
  mass, so it is not used.
- Widths just above a power of two would make return weights nearly 1 and the bound simpler,
  but none fits in 50 values (`../results/golf_treetop_pow2.txt`): widths near 1100 are too
  small and widths near 2060 exceed the signing budget.

**Still open for step 1**

1. The bound for 10 to 24 signatures (70% of the average comes from 12 or fewer, 17% from 8
   or fewer), and a tail bound beyond that.
2. A form the Lean kernel can replay. The three-tracked transfer matrices have 12,240 states
   and the block tables are built with formal counters; neither is close to what the
   leader's certificate replays (8-column rows per load). This needs a redesign, not a port.
3. Proofs of the steps (as listed in `../BOUND.md`, plus the tree-top ones).

## Correction, later on 7 December: the tree-top sampler over-counted

`treetop_check.py` handed the structure below layer `i0` to `ring.Ring`, which counts a
covered suffix from every one of the `m` positions of its first layer. In the tree only
`2^i0` of them are nodes, and one signature's sibling plus another's path can make a
position that is not a node look computable. Fixed: the count is now limited to real nodes
(`R.allowed`). Everything sampled for tree-top instances before the fix understated security:
`../results/golf_treetop_check.txt`, `golf_treetop_check50.txt`, `golf_treetop_pair.txt`,
`golf_treetop_bound_check.txt`, and the "count is 0.1 to 1.0 bits optimistic" correction
derived from them (so the 114.7-bit "best estimate" above should read about 115.0).

With the fix (`../results/golf_treetop_bound_debug2.txt`, two blocks, millions of samples):

| Signatures | Sampled | Count, three tracked | Bound, three tracked |
| --- | --- | --- | --- |
| 2 | 30.71 | 30.61 | 30.67 |
| 4 | 27.90 | 27.82 | 27.77 |
| 8 | 25.27 | 25.21 | 24.90 |
| 16 | 22.57 | 22.57 | 21.70 |
| 24 | 20.90 | 21.01 | 19.63 |

The count is within 0.1 bit of the truth, and the bound is on the safe side in every row.

**Full-size bound, 1 to 22 signatures** (`simple` mode, three tracked; files
`../results/golf_treetop_bound_K3*.txt`): 125.81, 122.18, 120.03, 118.02, 116.29, 114.75,
113.36, 112.09, 110.91, 109.80, 108.77, 107.79, 106.86, 105.97, 105.13, 104.32, 103.54,
102.79, 102.06, 101.36, 100.68 bits for 2 to 22. Averaged at the leader's load: 113.5 bits
over keys with at most 22 signatures. Keys with more have probability 2^-26.5 and still need
a bound; if theirs were 2^-90 the average would be 113.3. That corresponds to roughly 3 extra
bytes for the larger node set, about 2,811 bytes in all.

The second-moment sampling (`golf_treetop_pair.txt`) was made with the old sampler and should
be redone; the conclusion (ratio growing by a large factor per block) is unlikely to change
but is unverified.

## 8 December: the record moved to 2,812 bytes

Accepted entries at `Layr-Labs/shrincs.golf` `69c7e71` (2,823, then 2,819, then 2,812).
What changed, from the definitions:

- The few-time signature was made weaker and cheaper, not better: still 51 values, certified
  mean coverage 2^-111.18 (was 2^-112.9), verify 476 compressions (was 525), build 533,310
  (was 573,214). Mean load 5.52, gate 1 in 109,297.
- The weaker coverage is paid for by a larger node set: radix 148 (was 132). Coverage takes
  13.4% of the per-query budget (was 3%).
- Verification compressions are the binding limit. The compressions freed in the few-time
  signature went to the Winternitz target sums, and layer 2 dropped from 21 chains to 20.
- New trick "PIS-2": chain starts from a cubic over GF(2^128), 2 PRF calls per leaf instead
  of 11, with a rule that keeps one start hidden. About 1% of signing.
- 170 values at 15 bytes plus a 170-byte mixed-radix integer; 2,550 + 65 + 27 + 170 = 2,812.

**Tree-top ring under the new budgets** (`../results/golf_treetop_vs2812.txt`; count with two
tracked signatures at load 5.52, no margin; the file's two header lines are stale):

| Values | Count, two tracked | Sign | Verify | Width, plain, ring layers | Code |
| --- | --- | --- | --- | --- | --- |
| 49 | 111.45 | 466,044 | 424 | 1693, 5, 38 | 6/4/10 |
| 50 | 113.86 | 477,895 | 429 | 1693, 5, 39 | 6/5/12 |
| 51 | 115.69 | 473,680 | 475 | 1427, 6, 40 | 7/5/12 |

The leader's few-time signature: 51 values, 533,310 to build, 476 to verify. The ring at 50
values is well inside both budgets (about 55,000 build and 47 verify compressions spare),
which is the same kind of room the leaders turned into a dropped Winternitz chain.

## The lighter bound (`treetop_light.py`)

A redesign of the bound aimed at kernel replay. Same lemmas as before, different bookkeeping:

- **Two signatures tracked on the route** (2,040 states for 7/5/14, not 12,240).
- **Further signatures on the route are stand-ins.** A stand-in stays or leaves like any
  signature, but at a layer it has to cover it is deep enough with the plain one-coordinate
  probability, independently of its other layers. This is an upper bound because the
  coordinates of a uniform fixed-sum codeword are negatively associated (independent
  log-concave variables conditioned on their sum; Joag-Dev and Proschan). At a block boundary
  a stand-in goes back to being tracked if there is room, which is exact since a new block is
  a new codeword. Without that step a lone stand-in is cheaper than a real signature and the
  bound collapses over many blocks.
- **The tree block is exact** with three tracked signatures (it has no outside events, so it
  reduces to a small table of "n start, n1 remain, k left").
- **No formal counters or block tables.** One pass over the layers per number of signatures,
  with bookkeeping `(stand-ins, a0, a1, a2, a3, f)`: signatures that stopped acting 0 to 3
  blocks back, and what a computed-from-children event left pending.
- **Computed from children** (step C): charged `x^2` with a factor for deeper witnesses; the
  signature next to the route then frees the next layer (1/2), steps onto the route (1/4) or
  does nothing (1/4), which is exact for the direct witness. Its two signatures are aged as
  if they had acted one block earlier, as in `ring_bound.py`.
- **Nobody acts more often than there are signatures**: every pool is capped by the number
  of signatures off the route times the largest weight.

Results (three tracked heavy bound in brackets; sampled truth for the short rings):

| Instance | Signatures | Light bound | Heavy bound | Sampled |
| --- | --- | --- | --- | --- |
| 2 blocks | 4 | 27.80 | (27.77) | 27.90 |
| 2 blocks | 24 | 19.75 | (19.63) | 20.90 |
| 3 blocks | 4 | 41.01 | (40.93) | 41.19 |
| 3 blocks | 8 | 37.62 | (37.46) | 38.12 |
| 3 blocks | 24 | 31.16 | (30.83) | 32.62 |
| full size, 7/5/14 | 2 | 125.80 | (125.81) | |
| full size, 7/5/14 | 4 | 120.11 | (120.03) | |
| full size, 7/5/14 | 8 | 113.53 | (113.36) | |

Three things in the prototype are not sound and must be replaced before it is a bound:
bookkeeping counters are clamped at small caps, states lighter than 1e-12 of the heaviest are
dropped (both amounts are printed), and the follow-up of deeper computed-from-children
witnesses is not modelled (only their probability is). The first version of this file used
"depth always enough" stand-ins and a permanent heavy class for step C; both were far too
loose and are gone.

## Longer chains in the tree block (the leader's "small capacity where nodes are many")

`treetop_light.py` now handles tree blocks with the same machinery as ring blocks (two tracked
plus stand-ins, no outside events) and accepts a separate depth code for them (`TREE=c,E`).
With that change it is slightly tighter than before and still below the sampled security in
all nine shortened-ring cases. Counter caps now scale with the number of signatures.

50-value set under the 2,812-byte entry's budgets (width 1693, 5 plain, 39 ring layers, ring
code 6/5/12), bound at 4 and 8 signatures:

| Tree-block code (chain, sum) | 4 signatures | 8 signatures | Extra verify | Peak memory |
| --- | --- | --- | --- | --- |
| 6, 12 (same as the ring) | 118.24 | 111.90 | 0 | 0.7 GB |
| 9, 18 | 118.63 | 112.23 | 21 | 4 GB |
| 12, 24 | 118.85 | 112.41 | 42 | 20 GB |

Build cost is unchanged to within about 6,000 compressions (2,016 tree nodes carry the longer
chains). The set has about 34 verify compressions spare after the smaller signature's lower
limit, so 9/18 fits and is worth about a third of a bit. Larger tree codes were not run: six
of them launched in parallel exhausted the machine's memory.

## 8 December, later: the record is 2,810 and a whole-signature model

**The 2,810-byte entry** (`33e6976`) is a re-tune: few-time signature made stronger and
costlier (certified 2^-111.88, verify 501, build 561,246, still 51 values), node radix 140,
gate 1 in 93,301, salt 96 bits, Winternitz sums 404/404/527/404, two first-step slots per
Winternitz layer. Per-query budget: 0.914 node + 0.084 coverage.

**`size_model.py`** models the whole signature: bytes, the signing moment budget, the
verification limit and the per-query security budget, re-tuning the Winternitz layers and the
gate around a given few-time signature. With the leader's own few-time signature it lands on
2,810 bytes, verify 2,304 and signing 3,743,146 (actual: 2,810, 2,304, about 3,743,147), with
their layer parameters. Results in `../results/golf_size_compare.txt`:

| Few-time signature | Size |
| --- | --- |
| Leader's BGS (51 values) | 2,810 |
| Ring, 50 values, 6/5/12, lighter bound as computed | 2,809 |
| Ring, 50 values, 7/5/14, lighter bound as computed | 2,811 |
| Ring 6/5/12, if the bound equalled the best estimate of the truth (+1.5 bits) | 2,796 |
| Ring 7/5/14, same assumption | 2,795 |

- The ring pays the first-moment coverage term, so it prefers a stronger gate than the leader
  (1 in 120,000 to 186,600) and has the signing budget for it.
- A loose bound costs twice: a larger node set, and then larger Winternitz target sums (the
  word count times the carry divisor must cover the node set), which use verification budget.
- With today's bound the ring is level with the record. A bound within a few tenths of a bit
  of the truth would be worth about 14 bytes.

**Where the bound's slack is** (`../results/golf_treetop_light_diagnostics.txt`, diagnostics,
not bounds; 6/5/12 at 4, 8, 12 signatures): setting the return weights to 1 gives +0.9, +1.1,
+1.3 bits; unused-signature weights to 1 gives +0.2, +0.4, +0.7; both +1.1, +1.4, +1.7. The
return weights are large because ages are kept per block of five layers and the worst gap in
the window (weight 3.31) has to be assumed. Finer ages are the next step.

**Also tried**
- Widths just above a power of two (`golf_treetop_nearpow2_vs2812.txt`): best 50-value set is
  width 2083, code 5/5/10, count 112.6 against 113.9 for width 1693; its bound is 2.1 bits
  lower at 4 signatures and 1.4 at 7. It verifies in 367 compressions against 429.
- Depth digits on all ten tree-top layers (no plain layers), tree code 9/18: +1.0 bit at 4
  signatures but -0.4 at 8 against five plain layers; the bound's treatment of many
  companions at the very top is loose. Not adopted.
- Second-moment sampling redone with the corrected sampler
  (`golf_treetop_pair_fixed.txt`): 2^8.6 at two blocks and 2^14.0 at three for 4 signatures,
  as before.

## Search driven by the final size (`size_search.py`)

Scan of 13 widths (1019 to 2203), chain lengths 4 to 8, blocks of 4 to 6, 4 to 6 plain layers,
47 to 52 values: 1,644 candidates, 556 not beaten on (values, build, verify, estimated
coverage). Each is scored by `size_model.fast_optimize` (Winternitz layers, gate and salt
re-tuned around it). For fixed chain counts, radix, gate and salt the size does not depend on
a layer's radix, sum or carry, so only feasibility is searched; that made scoring instant.

The coverage curve in the search is a stand-in: the two-tracked count minus a correction by
number of signatures. `MODE=truth` corrects to the best estimate of the truth (the
three-tracked count), `MODE=bound` to the lighter bound with block ages.
Outputs: `../results/golf_size_search_truth.txt`, `golf_size_search_bound.txt`.

| Scored against | Best found | Leader |
| --- | --- | --- |
| Best estimate of the truth | 2,794 to 2,795 bytes (many 50-value sets; 49-value sets at 2,795) | 2,810 |
| Lighter bound, block ages | 2,798 bytes (width 2053 or 2083, 5 plain, 38 ring layers, 6/5/12) | 2,810 |

- The top line of the truth-mode list, a 48-value set at 2,787 bytes (width 1693, 4 plain
  layers, 37 ring layers, 8/4/11), does not survive: with only 4 plain layers the generic
  correction is too small. Its own three-tracked count is 0.5 to 2.2 bits below its
  two-tracked count, and with that curve the set is infeasible
  (`../results/golf_finalists_count3.txt`).
- Width 2053, 5 plain, 38 ring layers, 6/5/12 (50 values, build 576,500, verify 429) holds up:
  2,795 bytes with its own three-tracked count (estimated mean 114.2 bits at load 5.56, gate
  1 in 104,725, radix 139, chains 22/22/20/22).
- The ring prefers a somewhat stronger gate than the leader and wider rings than before,
  because the 2,810-byte entry's larger few-time-signature budget (561,246 build) and the
  first-moment accounting both reward coverage.

**Per-layer ages in the lighter bound.** `treetop_light.py` now keeps the exact number of
layers since each recently active signature last acted (for up to `R_EXACT` of them; further
ones are held at the largest return weight until their window ends). On width 1693, 6/5/12
at full size with `R_EXACT=2`: 118.98 bits at 4 signatures and 112.57 at 8, against 118.24
and 111.81 with block ages (+0.74, +0.76). It is about eight times slower.
