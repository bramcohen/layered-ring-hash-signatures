# Ring against the shrincspl.us leaders

Work on the branch `bramcohen/shrincs-golf`: the competition's cost rules, the leading entry
taken apart, and a ring put in place of its few-time signature.

- `rules.py`: the competition's resource rules (signing and keygen tail bounds, verification
  cap, constants).
- `LEADER.md`: the leading entry at 2,824 bytes: structure, where the bytes go, the size
  tricks, resources used, security accounting.
- `ring_vs_leader.py`: searches ring parameters under the budgets the leader gives its
  few-time signature, at its load and at higher loads from a shorter hypertree. Output in
  `../results/golf_ring_vs_leader.txt`. Six workers, about 7% of memory, 12 minutes; the scan
  is cached in `ring_scan_cache_n2.pkl` (not in the repository).

## Result

The ring does not beat the leader's few-time signature under these rules.

| Hypertree | Mean load | Ring values needed | Leader's BGS | Projected size |
| --- | --- | --- | --- | --- |
| As the leader's | 5.3 | 53 | 51 | about 2,856 bytes (+32) |
| One bottom tree halved | 10.6 | 53 | | about 2,840 bytes (+16) |
| Two halved | 21.1 | 55 | | about 2,856 bytes (+32) |
| Three halvings | 42.2 | 56 | | about 2,856 bytes (+32) |

- "Values needed" is the fewest ring values whose coverage reaches the leader's certified
  2^-112.9 within its signing and verification budgets for the few-time signature.
- The ring figures use the layer-by-layer count with two tracked signatures, which is
  unproven and about half a bit optimistic. The leader's figure is certified in Lean.
- With no cost limits at all the ring reaches 51 values (width 2029, 40 layers, 9-step
  chains), at 816,000 compressions against the leader's 573,000. It never reaches 50 in the
  grid searched (widths up to 8192, chains up to 9 steps, block sums up to 18).

## Tree-top ring

`treetop.py` models the variant in which every route enters at node 0, so the first
`floor(log2 m)` layers are a binary tree and need no separate top tree. The first few layers
carry no chains ("plain"); the remaining tree layers and the ring layers carry chains as
before. Output in `../results/golf_treetop.txt` (four workers, about 35 minutes).

| Values | Count, bits | Sign | Verify | Width | Plain | Ring layers | Chain, block, sum | Projected size |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 50 | 115.94 | 545,906 | 491 | 1693 | 5 | 39 | 7, 5, 14 | about 2,808 bytes (-16) |
| 51 | 117.69 | 559,066 | 493 | 1693 | 6 | 40 | 7, 5, 14 | about 2,824 bytes |
| 52 | 119.39 | 571,842 | 495 | 1693 | 7 | 41 | 7, 5, 14 | about 2,840 bytes |

- By the count, a tree-top ring of 50 values is inside the leader's signing and verification
  budgets with 3 bits to spare over its certified 112.9. Nothing with 49 values passed.
- The search required one bit of margin over the leader's figure. `treetop_check.py` found the
  count 0.1 to 0.6 bits optimistic for tree-top instances with 5 plain layers on small rings,
  and much worse with 3, so fewer than 5 plain layers were not searched.
- **Check of the 50-value set** (`treetop_check50.py`, output in
  `../results/golf_treetop_check50.txt`). With three tracked signatures the full-size average
  is 115.05 bits, 0.9 below the two-tracked figure. Exact sampling on rings shortened to two
  and three blocks with the same width and depth code shows the three-tracked count still
  optimistic, by 0.07 bits at 4 signatures, 0.3 at 8, 0.7 at 16 and 1.0 at 24. The gap is the
  same at two and three blocks, so it comes from the top, not from each block. Subtracting it
  gives about 114.7 bits at full size, 1.8 above the leader's 112.9. The one bit of margin
  the search used was therefore too small for the two-tracked count (it is about 1.3 bits
  optimistic here); the 50-value set survives, but sets that only just passed might not.
- This is a projection, not an entry. The count is unproven, the tree-top model has only been
  checked on small instances, and a submission needs a Lean coverage certificate and RV64IM
  programs, none of which exist for the ring.

## What this says about the paper

The paper compares the ring with BGS-CC parameter sets from the Blockstream search, which its
authors describe as not converged, and finds the ring ahead by 11 values at the draft's
signing cost. The competition's leaders run a BGS variant tuned far beyond those sets
(shared owners, edge chains only, weighted codewords), and against that variant the ring is
behind by two values. The paper's comparison should be read with that in mind.

## Not done

- No model of the full hypertree with the leaders' packing: the comparison swaps the few-time
  signature only and prices the rest from the leader's own figures.
- None of the leaders' few-time tricks has been tried on the ring. Weighted codewords are the
  obvious candidate.
- Nothing here is a submission. That needs RISC-V programs and Lean proofs, including a
  coverage certificate the ring does not have (see `../BOUND.md`).
