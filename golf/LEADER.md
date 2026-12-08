# The leading shrincspl.us entry, as of 7 December 2026

Extracted from the accepted submission in `github.com/Layr-Labs/shrincs.golf` at commit
`b82af29` (`submission/ShrincsGolfCandidate/M167_2832`), claim `S = 2824`, `A = 17172`,
`C = 564800`. Numbers are from definitions and checked theorems, not from comments, several of
which are stale. Items marked (derived) are arithmetic on those definitions.

## Rules it is tuned against

| Rule | Value |
| --- | --- |
| Keygen | `E[2^(16 N / 395,263)] <= 2^16` |
| Signing | `E[2^(16 N / 3,744,996)] <= 2^16` |
| Verification, every input | `5024 N <= 4121 S` (2,316 compressions at 2,824 bytes) and at most `200 S` cycles |
| Security | forgery probability at most `Q / 2^127` with `Q` hash calls, 2^40 signing requests |
| Cost of a hash call | one compression per 64 bytes of input |

The budgets are SLH-DSA with (h, d, k, a, w) = (40, 5, 9, 16, 64) under the Blockstream
SPHINCS-Parameters model.

## Structure

- **Hypertree**: 4 layers of heights 10, 10, 9, 9 with only 992, 992, 512, 416 real leaves per
  tree (the rest are cheap padding), 2^37.6 bottom positions. Mean load 5.28 signatures per
  position over the lifetime (derived).
- **Winternitz layers** (target sum, no checksum, a counter per layer):

  | Layer | Chains | Radix | Target sum | Counter bits | Tries per signature |
  | --- | --- | --- | --- | --- | --- |
  | 0, 1 | 22 | 43 | 419 | 19.3 | about 40,936 |
  | 2 | 21 | 53 | 470 | 19.5 | about 34,770 |
  | 3 (top) | 22 | 43 | 419 | 21.3 | about 40,936 |

- **Few-time signature**: a BGS design with shared ("De Bruijn") owners. 12 rounds; round 0
  has 16 owner trees of 16 leaves, rounds 1 to 10 have 256 owner trees of 16 leaves, round 11
  has 256 owners of 4 leaves. Every tree edge carries a short chain (capacities 7 to 16); the
  per-round chain positions form a fixed-sum codeword (sums 12, 10, 21). Codewords are drawn
  with non-uniform weights tuned to reduce coverage.
- **Message hash gate**: the salt is retried until the digest passes a gate with probability
  about 1/128,841 (17 bits).

## Where the 2,824 bytes go

171 node values, 5 carried remainders, a 96-bit salt and four counters:

| Part | Count | Bits each | Bytes (derived) |
| --- | --- | --- | --- |
| Few-time signature: chain values | 47 | 128.0 | 752 |
| Few-time signature: Merkle values | 4 | 127.0 | 64 |
| Winternitz chain values | 87 | 128.0 | 1,392 |
| Hypertree Merkle values | 33 | 127.0 | 524 |
| Carried remainders (four layer-0 auth nodes, one top node) | 5 | about 111 | 70 |
| Salt | 1 | 96 | 12 |
| Counters | 4 | 19 to 21 | 10 |

So the few-time signature is 51 values, about 816 bytes, and the hypertree about 2,000.

## Size tricks

- **Node values are not a whole number of bytes.** A Merkle node lives in a set of size
  132 * 2^120 (127.04 bits), a chain value in 132 * 2^121. The low 120 bits of each are stored
  raw; all the top digits go into one mixed-radix integer of 166 bytes. The radix 132 was
  walked down from 167 one step per byte; at about 128 the per-query security term reaches
  the whole budget, so this lever is nearly spent (derived).
- **Carried bits.** The grinding that makes a Winternitz codeword valid also fixes about 15
  bits of the neighbouring authentication node, and the message-hash gate fixes about 17 bits
  of the top node. Those bits are left out of the signature.
- **No root hashes.** A tree's two top children go straight into the next layer's hash.
- **96-bit salt in counter mode**, justified by a separate argument about early hits.
- **Target-sum Winternitz with a full-capacity ranking** of valid digit vectors, so nothing is
  wasted on a checksum.
- **Trees that are not full**, to land exactly on the keygen and signing budgets.

## Resources used

| | Used | Limit |
| --- | --- | --- |
| Keygen | 392,639 | 395,263 |
| Signing (moment-equivalent) | 3,734,950 | 3,744,996 |
| Verification | 2,316 | 2,316 |
| Verification cycles | 564,800 | 564,800 |

Per signature the few-time signature costs 573,214 compressions to build and 525 to verify.
The top tree is rebuilt on every signature (392,638).

## Security accounting

Per hash query, in units of 2^-127:

| Term | Value |
| --- | --- |
| Worst ordinary query (second preimage on a 127.04-bit node) | 0.9697 |
| Coverage, second-moment part | 0.0244 |
| Coverage, high-load part | 0.0052 |
| Total | 0.9992 |

- Node size takes 97% of the budget. Coverage gets 3%.
- Mean coverage of a fresh digest is certified at 2^-112.9, on top of the 17-bit gate.
- The coverage certificate is an exact dynamic programme over the 12 rounds, replayed in the
  Lean kernel for each load from 0 to 64, plus a two-target version for the second moment.
  It is exact because the rounds of a BGS forest are independent given the load.

Certified coverage of the few-time signature by load (bits, before the gate):

| Signatures already at the position | 1 | 2 | 4 | 6 | 8 | 12 | 17 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Bits | 140.7 | 128.7 | 121.8 | 117.2 | 113.7 | 108.1 | 102.6 |
