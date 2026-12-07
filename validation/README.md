# Independent bounded validation — 2026-12-07

Baseline: `a7f50dd6cb7350d2795037260483747396971be1`.
This is a research harness, not a signature implementation or security audit.
No production signing code or upstream analysis code was changed.

## Scope and independence

`independent.py` builds a symbolic dependency DAG directly from the paper's
shared-chain construction. It seeds only public padding and signature disclosures,
propagates knowledge through hash gates with a queue, and enumerates all target
revelation sets. It does not call upstream `covered` or `brute_force`.
It assumes ideal forward-only computation, without hash collisions/preimages.
Target enumeration and signature generation are independent of `Ring.sample`.
A history may repeat a signature: sampling is with replacement.

`probe.py` checks parity, exhaustively averages one-signature histories, and samples
small-depth-code examples beyond the offset wrap depth. `exhaustive.py` weights
unordered histories by their permutation multiplicity to recover the uniform
ordered-history distribution. Only cases marked `independent_oracle=true` in that
file use both counters. `confirm.py` uses both for every history.

## Results

* 360 initial parity checks across five parameter sets, including padding,
  wraparound, empty histories, and 1–8 prior signatures: agreement.
* Another 2,926 unordered histories in the first exhaustive two-signature case,
  and 252,529 in the three confirmation cases: agreement between both counters.
* Six one-signature expectations exhaustively enumerated (16,992 histories)
  using the upstream counter after parity testing.
* 48,000 sampled histories over 12 configurations, with fixed seeds, separate
  half means and top-1% contributions saved. These are diagnostics, not reliable
  estimates for advertised full-size parameters.

### Exact counterexample to a general conservative-bound interpretation

For `(m,D,c,g,E)=(19,1,2,2,2)`, shared chains, halving offsets, `q=2`:

* Exact coverage: `31426/1481544 = 0.021211654868164564`.
* Approximation: `0.020944520732844925`.
* Approximation overstates security by **0.0182843 bits** (~1.28% coverage ratio).
* All 6,555 unordered histories checked with both implementations, representing
  12,996 equally likely ordered histories and 114 possible targets.
* `nmax=2,3,4` give the same model result: the effect is not the tracking cap.
* `q/m=2/19 < 0.15`; 19 is prime and 2 has order 18 modulo 19.

This is a tiny, shallow valid construction instance, NOT an advertised parameter
set (in particular g=2 is outside the parameter-search grid). The paper already
says its count is approximate and offers no proved conservative bound. This is a
useful concrete regression fixture, not a refutation of its stated limitations.

The error also goes the other way: exhaustive `(19,2,2,3,2), q=2` gives
`616664/94818816 = 0.006503603672925002` versus model `0.007117562650360619`,
understating security by 0.130144 bits. Do not apply a universal signed correction.

At `(29,23,1,2,1), q=4`, sampling suggests the nmax=3 model overestimates coverage
by ~4.94x (understates security by 2.305 bits). Independent sample-half mean counts
272.822 / 280.1675; top 1% supplies ~10.95% of the sampled total. This is diagnostic
only, uses toy depth codes, and does not establish a rigorous error bound.

### Full-size analysis: interpolation sensitivity

`production.py` keeps the author's 1x ring parameters `(1019,44,6,5,12)` and
Poisson mean 8. It compares the published sparse-q/log-linear interpolation with
direct evaluation of every integer q through 80. These are two ways to aggregate
THE SAME APPROXIMATE MODEL, not an exact full-size coverage computation.

With nmax=2, the published interpolation is reproduced: **113.603225784 bits**
before retries. Dense evaluation gives **113.518483471 bits**: interpolation adds
**0.084742313 bits** of optimism. This is small relative to the one-bit margin,
but avoidable. It does not by itself invalidate the chosen security target.

With nmax=3, interpolation gives **113.064374918 bits** and dense evaluation
**112.976472239 bits**, an additional **0.087902679-bit** interpolation effect.
Comparing the original nmax=2 interpolation with nmax=3 dense evaluation consumes
**0.626753545 bits** of modeled margin at a fixed retry threshold. That is still
less than one bit; the remaining approximation errors are not bounded by this test.

The original output records the finite Poisson tail sum through 400. A separate
full-tail geometric bound is saved in `tail-check.json`, below 9.1e-52, negligible
against the modeled ~1e-34 probabilities. The reproduction script now uses that
full-tail bound directly. These are floating-point calculations, not interval proofs.

Nmax=2 and nmax=3 completed. Nmax=3 used about 5.6 GiB resident memory and 82 seconds;
the run was intentionally stopped before completing nmax=4. No nmax=4 full-size
result is claimed. The script now defaults to 2 and 3; 4+ requires explicit opt-in.

See `production.jsonl` for completed nmax settings. Higher nmax experiments are
resource-sensitive and should not be assumed completed unless a corresponding
`production_1x` record exists. A built-state record alone is not a result.

## Reproduce

Python 3.9.6, numpy 2.0.2, scipy 1.13.1 were used.
From repository root, in a virtualenv with numpy/scipy installed:

```
python -m unittest discover -s validation -p 'test_*.py' -v
python validation/probe.py > validation/results.jsonl
python validation/exhaustive.py > validation/exhaustive.jsonl
python validation/confirm.py > validation/confirm.jsonl
python validation/production.py > validation/production.jsonl
```

The tests assert exact integer fixtures, model direction, nmax invariance,
empty-history, self-coverage, duplicate-history idempotence, monotonicity, and
independent/upstream parity. Nine unittest methods passed, including six tests for the averaging helper.

## Reusable direct-averaging helper

`coverage_average.py` evaluates every integer q, includes q=0, validates the
callback probabilities, and returns the partial probability plus a geometric
bound for the entire omitted Poisson tail. It has no numpy/scipy dependency.
The bound applies only to the aggregation tail assuming coverage is in [0,1];
it does not turn `RingExact` into a security bound. Floating-point underflow and
rounding are not certified. Very small error intervals can round to equal bit
endpoints; inspect the separately returned tail bound.

Run the 1x model without the external SPHINCS-Parameters dependency:

```
python validation/direct_average.py             # nmax=2, qmax=80
python validation/direct_average.py --nmax 3     # several GiB RAM
```

The CLI restricts qmax to 8..152 for mean 8 and the paper's q/m <= .15 regime.
For q above the cutoff, the tail bound uses only C(q)<=1, not that approximate
recurrence. A small qmax may produce a uselessly wide interval; both endpoints
and the tail are deliberately reported rather than silently discarded.

This change is additive: it does not rewrite the paper or stored baseline
numbers, retune parameters, or change `final_nums.py`/the parameter search.
The latter remain available for comparing the original interpolation.

## Recommended contribution

Lead with reproducibility, not a vulnerability claim: offer the small exact
expectation fixtures and direct-q averaging as a validation improvement.
A later formalization should define the coverage experiment precisely and bound
model error; proving the implementation matches an approximate recurrence does
not prove that recurrence upper-bounds actual coverage.

Unresolved: full-size exact coverage, a rigorous error bound, larger nmax
convergence, the 8x parameter set, a hash-assumption security reduction, and
an independent cryptographic review. Nothing here establishes a forgery attack.
