# Proof plan: a coverage bound for the tree-top ring

Status on 8 December 2026. This is the plan for the Lean development in this directory, for
the general tree-top ring (any odd width `m`, any number of layers, any chain length). The
parameters are fixed only at the end, when the numerical bound is replayed.

The project is pinned to Lean 4.33.1 and Mathlib v4.33.1, the versions the shrincspl.us
competition uses. `lake exe cache get && lake build` builds it; `lake env lean Audit.lean`
prints the axioms each theorem depends on (only `propext`, `Classical.choice`, `Quot.sound`).
There is no `sorry`.

## What is to be proved

For every number of signatures `q`:

    Pr[ a uniformly random target is Covered by q uniformly random signatures ]  <=  B(q)

where `Covered` is the forward-computation closure of `TreeTopModel.lean` and `B(q)` is the
number computed by the lighter bound (`golf/treetop_light.py`), redone in exact arithmetic.
The competition's security argument then needs only the mean of `B` over the load
distribution (first-moment route, see `golf/LEADER2.md`).

## Done

`RingCert/TreeTop.lean` (positions)

| Theorem | Statement |
| --- | --- |
| `shift_eq` | `2^i * position = 2 * prefix`: the ring is the doubling map `n -> 2n + bit (mod m)` |
| `same_node_iff` | two routes share a node of layer `i` iff their `i`-bit prefixes agree mod `m` |
| `tree_inj`, `tree_same_node_iff` | while `2^i <= m`, same node iff same first `i` bits: the top is a tree |
| `same_sibling_tree` | in the tree, a signature with the target's sibling is on the target's route and takes its step |
| `on_sibling_tree` | in the tree, a signature standing on the target's sibling has just left its route |
| `card_modEq_le`, `card_prefix_at_node_le` | at most `ceil(2^i / m)` of the `2^i` prefixes are at a given node |

`RingCert/TreeTopModel.lean` (the model)

| Theorem | Statement |
| --- | --- |
| `Known.mono`, `Covered.mono` | more signatures never hurt the forger |
| `Known.chain_le`, `Known.sec_le` | chains run forwards |
| `path_node_known` | every signature makes the value of each node on its own route computable |
| `sibling_free_of_on_sibling` | a signature standing on the target's sibling frees that layer |
| `chain_normal`, `chain_of_normal` | a chain point is known iff the node's value is computable or a signature disclosed a point at or before it |
| `sec_normal` | a known bottom-secret point was disclosed by a signature ending there |
| `node_cases` | a node's value comes from the bottom secret, from its two children's chain ends, or from an outright disclosure |
| `layer_cases` | a layer of the target is covered by a signature with the same sibling and at least its depth, or by the sibling's value being computable |
| `covered_self` | a signature covers itself |

`RingCert/Basic.lean`, `RingCert/Model.lean` (from the plain ring, still used)

`pattern_eq_of_le_of_sum_eq` (fixed-sum rule), `no_early_return`, `no_early_return_zmod`
(Lemma N), `signed_bits_injective` (behind Lemma R), and the plain-ring model.

## To do, in order

1. **Explanations.** Define, by recursion on the layer, what it means for a node to be
   *touched* and *computable* in terms of where signatures stand (not in terms of `Known`):
   a node is computable iff a signature passes through it, or it is disclosed outright, or
   both children are touched; a child is touched iff it is computable or a signature
   discloses a point of its chain. Prove `Known (chain L w 0)` iff computable. This turns
   `Covered` into a statement about positions and depths only. `node_cases`, `layer_cases`
   and `path_node_known` are the two directions' main steps.
2. **Who can touch what.** Translate "has the same sibling" and "stands on the sibling" into
   prefix arithmetic with `same_node_iff`: on the route taking the same step; at the other
   parent moving away (reveals) or onto it (frees). In the tree only the first exists
   (`same_sibling_tree`, `on_sibling_tree` are that case).
3. **Lemma N in prefix form.** After its last action a signature's prefix differs from the
   target's by a known small amount; restate `no_early_return` with `same_node_iff` so that
   "cannot act again for `G1` layers" is a statement about `pre`.
4. **Lemma R, counting form.** From `card_modEq_le`: given a signature's bits up to its last
   action, at most `ceil(2^L / m)` of its `2^L` continuations put it at a given node `L`
   layers later, for every choice of the target's bits. Needs the bijection between `L` free
   bits and an interval of prefixes.
5. **Probability space.** Uniform signatures as `(bits, depths)` with depths a uniform
   fixed-sum codeword per block; the target likewise; coverage probability as a count.
6. **The on-route process is exact.** Signatures that share the target's prefix follow it with
   probability 1/2 per layer independently; their depths are independent codewords.
7. **Stand-ins.** For the fixed-sum code, `Pr[d_u >= a_u for all u in U] <= prod_u Pr[d_u >= a_u]`.
   Either the general negative-association theorem, or (simpler) a finite check for the
   chosen code replayed by the kernel.
8. **The union bound.** Every covered (target, signatures) pair has an explanation in the
   sense of the bound: tracked signatures on the route, stand-ins, outside helpers and
   joiners weighted by Lemma R, computed-from-children events. Sum of weights equals the
   transfer-matrix expression.
9. **Exact arithmetic and replay.** The bound as a function on naturals with upward rounding;
   kernel replay for the chosen parameters and each `q`; the tail for large `q`.
10. **Glue to the competition's generic layer**: monotone `covered`, the mean over the load,
    the crude second moment.

Items 1 to 4 are structural and parameter-free. Item 8 is the hard one. Item 9 decides whether
the bookkeeping of `treetop_light.py` has to be simplified (its state is far larger than what
the leading entry replays).
