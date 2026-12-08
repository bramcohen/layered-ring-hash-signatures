# RingCert

**See `PROOF_PLAN.md` for what is proved, what is planned and in what order.** The project is
pinned to Lean 4.33.1 and Mathlib v4.33.1, the versions the shrincspl.us competition uses.
`RingCert/TreeTop.lean` and `RingCert/TreeTopModel.lean` are the tree-top ring (positions and
the forward-computation model); the two files described below are the plain ring.

Lean 4 (Mathlib) statements and proofs for the coverage bound of the layered-ring few-time
signature. See `BOUND.md` in the analysis repository for how they fit together and for what
is not yet proved.

    lake exe cache get
    lake build
    lake env lean Audit.lean     # prints the axioms each theorem depends on

`RingCert/Basic.lean`

- `pattern_eq_of_le_of_sum_eq`: the fixed-sum rule.
- `abs_sum_pow_le`, `no_early_return`, `no_early_return_zmod`: a signature that has acted on
  the route cannot act on it again while `(κ + 1) * 2 ^ G ≤ m`.
- `signed_bits_injective`: different branch patterns put a signature at different distances
  from the route.

`RingCert/Model.lean`

- the ring, signatures, forward computation (`Known`) and coverage (`Covered`);
- `card_at_node`: a uniform signature is at a given node of a given layer with probability
  exactly `1 / m`;
- `Known.mono`, `Covered.mono`: more signatures never reduce coverage.

There is no `sorry` in the project. The coverage bound itself is not proved here.
