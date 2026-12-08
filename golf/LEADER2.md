# The leading entry at 2,812 bytes: second pass (8 December 2026)

From three read-throughs of `Layr-Labs/shrincs.golf` at `69c7e71` (definitions and theorem
statements; items marked "inference" are not proved there). Supersedes parts of `LEADER.md`.

## The few-time signature is a De Bruijn graph with chains

- A digest gives `uInit` (4 bits), 12 leaf choices (11 of 4 bits, one of 2 bits) and 12
  codeword ranks. Round `r` uses the owner tree named by the previous two leaf choices:
  `owner[r+1] = (owner[r] % 16) * 16 + leaf[r]` (`bgsOwnerOf`, `HMsgCode.lean:268`).
- Leaf `lf` of owner `ow` is a hash of the root of child owner `(ow % 16) * 16 + lf`, so the
  16 owners with the same low nibble share their 16 children. It is a layered graph in which
  every owner tree has 16 parents: 256 owners of 16 leaves per round, 4 binary levels per
  round, so about 46 binary levels in all and on average about 1,900 nodes per level.
- Every tree node is pushed through `cap(depth)` chain steps before it is merged with its
  sibling; the signature gives the sibling's chain at `cap - digit`. Capacities by depth,
  top first: (6, 8, 9, 9) sum 11 in round 0, (6, 7, 7, 4) sum 9 in rounds 1 to 10, and
  (9, 14, guard 19) sum 20 in round 11. Small capacity where nodes are many.
- Rounds 0 to 10 hold no secrets (a node's chain starts from the hash of its children). All
  secrets are in round 11.
- 51 values: 4 sibling chain values in each of rounds 0 to 10, 2 in round 11, one guard
  value, 3 Merkle nodes and one top sibling.
- Build 533,310 = 256 * 155 + 10 * 256 * 191 + 16 * 291 + 14. Verify 476 = 48 + 10 * 38 +
  45 + 3; a middle round costs the capacities plus the block sum plus 5 hashes.

**This is the same kind of object as the ring**: layers of nodes with several parents each,
a chain per node, a route chosen by the digest, sibling chains opened at digit depths, digits
in fixed-sum blocks. The differences are the arity (16-ary trees between merges), the width
that alternates between 512 and 4,096 nodes inside a round, and, decisively for proofs, the
**finite memory**: where a route is depends only on its last 8 bits (two nibbles).

## Why its coverage certificate is small

- Two routes are in the same owner exactly when their last two leaf choices agree. So
  "how many earlier signatures share my owner" and "how many share my last nibble" form a
  Markov chain with Binomial(., 1/16) steps (`owner_transition`, `OccOwner.lean:105`).
- The dynamic programme's state per load is those two counts (capped at 6 and 25), with an
  exact inclusion-exclusion table for one round. That is the "8-column row".
- Indirect coverage (an owner all of whose 16 children are known) is split off as a rare
  event `BU` and bounded separately (2^-131 in total).
- Certified direct coverage by load: 136.7, 127.0, 120.2, 115.8, 112.3, 106.8, 101.5 bits
  at 1, 2, 4, 6, 8, 12, 17 signatures; mean 2^-111.18 at load 5.52.

## The ring with a power-of-two width has the same finite memory

The paper's ring uses width `m` prime with offsets `2^-i mod m`. Relabelling node `j` of
layer `i` as `2^i * j` turns the step into `j -> 2j + bit (mod m)`. For odd `m` an old
disagreement between two routes can cancel modulo `m` many layers later, which is where the
return weights of Lemma R (up to 3.98 / m, worst case over the target's bits) come from.

With `m = 2^k` and the step `j -> 2j + bit (mod 2^k)` (the binary De Bruijn graph), a node is
the last `k` branch bits. Then:

- a signature is on the target's route at layer `i` exactly when its last `k` bits agree
  with the target's;
- after a disagreement it cannot be back for exactly `k` layers, and after that it is at any
  given node with chance exactly `2^-k`, whatever happened before the window. No return
  weights above 1, no worst case over the target's bits;
- with all routes starting at one node, the first `k` layers are a binary tree: the tree top
  comes for free, and widths are 1,024 or 2,048 with no primality condition.

For the bound this removes Lemmas N and R and their weights (3.31 and 1.65 for width 1693,
1.7 for unused signatures in the first ring layers). It may also allow an exact programme in
the leader's style, with state "agreement run lengths near k" in place of ages. Not yet
analysed or sampled; the paper's construction would need this variant described.

## Weighted codewords

Integer multiplicities per codeword summing to the rank radix (512 or 2,048); the digest's
rank selects through a cumulative table (`BgsCode.lean`). The weights favour extreme words
and zero out 64 of 311 and 14 of 143 words in two of the three round types, at an entropy
cost of 0.55, 0.07 and 0.26 bits per round. The gain is not stated. Nothing about the
mechanism is specific to BGS.

## What the generic security layer needs from a different few-time signature

HEAD uses `r97Cost_le_r97` (`MaxFormClosure.lean:711`):
`cost <= Q * B + e^-255 + theta (Q q + (Q q)^2) + m2 / theta`.

- `covered` monotone; digest = uniform position times body.
- `MaxFormHyp`: `E[max(c, a cov)] <= B`. For a first-moment route use the same closing lemma
  with the "low" part zero: `B = c + a * mean`. No split by load is needed.
- `Cov2Hyp`: `E[cov^2] <= m2`, for the early-hit term (a message-hash query that lands on the
  salt of a message signed later). `secondMoment_covDen_le` (`VarDecomp.lean:503`) is generic
  and gives, by inference, `m2 <= mean^2 + mean / positions`, about 2^-150.5 for mean 2^-113.
  That costs about 0.10 units of 2^-127; a 104-bit salt instead of 97 brings it to 0.01.
- Mean coverage is the binomial average of per-load coverage (`mean_covDen_eq`); loads of 65
  and above are charged in full.
- The reduction needs, for the new signature: a `Disclosed` predicate with upward closure, a
  backward extraction lemma (an accepting run whose inputs are all disclosed implies the
  digest is covered), per-site query costs, and an analogue of `BadHalfCasc` wherever a hash
  with several secret inputs can have only some of them disclosed.

## Budgets

- Signing, in compressions: top tree 394,445; few-time signature 533,310; hypertree layers
  0 and 1: 896,190 each; layer 2: 649,726; layer 3: 516. Deterministic total 3,370,377.
  Retry loops in moment-equivalent terms: message gate 132,057; Winternitz 56,048 for each of
  three layers and 64,642 for layer 2. Total about 3,735,220 of 3,744,996; certified slack
  8,902.
- A loop with success `p` and cost `k` per try counts as `-L ln(1 - k / (p L))` with
  `L = B / (16 ln 2) = 337,680`. One more gate bit costs about 220,000; one more Winternitz
  bit about 67,000 to 80,000.
- A few-time signature costing `X` to build changes the total by exactly `X - 533,310`.
- Verification 2,306 = 1 + 476 + 426 + 426 + 551 + 426. Verifier chain work per layer equals
  the target sum. One unit of target sum is worth about 2.6% in grinding tries.
- Keygen is the top tree plus a root hash, 394,445 of 395,263, independent of the few-time
  signature. Its image is 442 instructions (not 107 as `LEADER.md` inferred).
- PIS-2: 2 PRF calls give four coefficients of a cubic over GF(2^128); chain `c` starts at
  its value at `c`, with no hash calls. Four disclosed starts would determine the rest, so
  codewords disclosing more than 3 raw starts are skipped. Using it for another signature's
  secret starts needs a cap on disclosed starts per polynomial across all signatures there.
- All hashes are one compression except the Winternitz leaf hash (6). A chain step is a
  header word, a tree word and one node.

## Correction: the power-of-two ring is worse, not better

Measured with an exact counter for the binary De Bruijn tree-top ring (`debruijn.py`, checked
against brute force; sampling in `../results/golf_debruijn_sample.txt`). Width 1,024, 5 plain
layers, code 7/5/14, sampled security minus the two-tracked count for the same width:

| Blocks | Signatures | Power-of-two ring | Prime ring (1693) |
| --- | --- | --- | --- |
| 2 | 8 | -0.79 | -0.35 |
| 2 | 16 | -1.42 | -0.74 |
| 3 | 8 | -1.27 | -0.30 |
| 3 | 16 | -2.23 | -0.73 |

The extra loss grows by about half a bit per ring block, so several bits at full size. The
reason: in the De Bruijn graph two nodes that differ in their oldest bit have the same two
children, so one signature through the buddy of a sibling passes through one child and
discloses the other's chain, which makes the sibling's value computable. In the prime ring
neighbours share one child and that takes two signatures. Any even width has this property
under the doubling step; any odd width has unbounded memory. The leader avoids both by merging
only once every four levels (16-ary owner trees: a co-owner discloses 1 of 16 children).

So the finite-memory route is closed for a binary ring with one chain per node. The prime
ring with the lighter bound stays.

# Third pass: the reduction and the machine layer (8 December 2026)

From two more read-throughs at `69c7e71`. Note their `parents` of a site are its hash inputs.

## The reduction

- **Circuit.** The whole key is one circuit of hash "sites" (one hash call each) over secret
  seeds; every site carries its position, layer, owner, depth, index and step in the hash
  input. A wire's value is the hash answer reduced to its node class.
- **Disclosure.** `Disclosed` (`SecDisclosed.lean:129`) is a closed-form predicate per site
  kind over the signatures at that position, with monotonicity and upward closure proved.
- **Per-query charge** (`probEvent_parentHit_le`, `SecProjO2Site.lean:703`): chance the
  query's inputs equal the still-secret inputs, plus the chance its answer equals the honest
  value. Undisclosed labels are independent uniforms.
- **A two-input hash with one input disclosed and one secret is already supported**, provided
  both the hidden input and the output are chain class: it is charged twice the chain mass,
  the same as a chain step. That is the ring's situation at every node, so the ring needs
  the chain size (one bit more than Merkle) for all of its node values and chain points, and
  no all-or-none argument there.
- **`BadHalfCasc`** exists only to keep "all or none" at the one Merkle-class two-input site
  at the top of the leader's signature. The ring needs an analogue only where its top meets a
  Merkle-class site.
- **Game hops:** drop the signing rejection cap (2^-145); plant all secrets eagerly; replace
  signing by emission of planted values with only message-hash queries ("detached"); bound
  ordinary queries by the per-site charge and project message-hash queries to the generic
  game; close. The few-time signature enters through the seed and site types, `Disclosed`,
  the extraction lemma, the per-site bill and its `covered`.
- **Extraction** (`bgsVerifyFtsM_backward`, `SecExtractBgs.lean:824`): from an accepting run
  in which every matching query has honest, disclosed inputs, conclude the signature's values
  are the canonical ones and the digest is covered. Top-down induction; about 720 lines for
  BGS, plus 1,168 for `Disclosed`.
- **For the ring** (inference): `Disclosed` becomes a least fixed point (both child ends
  disclosed implies the node and its chain are), `covered` is "every label the verifier
  consumes is disclosed", and the coverage bound must be stated for that closure. This is the
  same forward-computation model as `lean/RingCert/Model.lean`.
- **Surviving positions:** a position is unusable if any of its four Winternitz grinds would
  fail within the counter cap; all but 2^-13.6 of positions survive, independent of the
  few-time signature.

## The machine layer

- **Images** are raw instruction-word and byte lists; no generator is in the repository, but
  label tables and layout files show they were tool-generated. Keygen 442 instructions;
  verify 1,606 plus 2,296 data bytes; sign 2,376 plus the same data. A = 22,288.
- **Proof method:** a symbolic executor over basic blocks, sound by a theorem, each block
  closed by kernel `rfl` (661 blocks); a continuation-style simulation relating each HASH
  call to an oracle query; ordinary induction for loops. Shared routines are proved once.
- **Obligations on the three images:** same output as the ideal program, same compression
  count, at least as many hash calls, verification cycles at most C, termination under 2^36.
  Completeness, budgets and security are then proved on the ideal programs alone.
- **What a new few-time signature must replace:** `bgs_verify` (253 instructions, 3,074 proof
  lines) and `bgs_build_owner` / `bgs_sign` (467 instructions, 7,772 lines); and probably the
  digest decode, codeword unranking and signature packing (about 13,500 more lines). Outside
  the machine layer: the scheme correctness, codes, extraction and count files for BGS, and
  the coverage certificate (53,425 lines).
- **Verification cycles:** the bound 562,400 = 200 * S is met with about 1.4% visible slack;
  hashes take 299,780 cycles, decoding about 186,000. The compression limit is the one that
  binds (less than one compression spare).
- **Completeness** is a union bound over all 2^256 messages against one oracle; the salt loop
  allows 2^26 trials and 16 rejections so the per-message terms survive that factor. The
  few-time signature never fails.
- **Termination:** signing is bounded by about 56.5e9 cycles of 2^36 = 68.7e9.
- **Kernel cost** is dominated by the coverage replay files, not the machine layer (inference
  from where the heartbeat limits and `decide +kernel` calls are).
