# Layered-ring few-time signature

Analysis code and parameter searches for the paper *A Layered-Ring Few-Time Signature for
Stateless Hash-Based Signatures* ([paper/ring-fts.pdf](paper/ring-fts.pdf), source in
[paper/ring-fts.tex](paper/ring-fts.tex)).

The ring is a few-time signature for the bottom of a SPHINCS-style stateless signature: a stack
of identical rings of hash nodes whose offsets halve from layer to layer. This repository holds
the coverage analysis and the searches behind the paper's numbers. It is not an implementation
of the signature scheme.

## Setup

Python 3 with numpy and scipy:

    pip install -r requirements.txt

The cost model and the stored BGS-CC parameter sets come from Blockstream Research's
[SPHINCS-Parameters](https://github.com/BlockstreamResearch/SPHINCS-Parameters). The results
here were produced with commit `b84af7a921639217e6f5e3368294bca5facd735a`:

    git clone https://github.com/BlockstreamResearch/SPHINCS-Parameters
    git -C SPHINCS-Parameters checkout b84af7a921639217e6f5e3368294bca5facd735a

Scripts that need the clone look for it in this order: the first command-line argument, the
`SPHINCS_PARAMETERS` environment variable, then `./SPHINCS-Parameters`.

## Reproducing the results

    ./reproduce.sh /path/to/SPHINCS-Parameters

runs every script and writes its output to `results/<name>.txt`. The files in `results/` are
the outputs of that script. Sampling scripts use fixed seeds and two worker processes, so their
numbers are reproducible. The searches and everything the paper
quotes finish in about five minutes on a multi-core machine; `val_exact.py`, a development
check with 1.5 million samples per point, takes about an hour.

## Where the paper's numbers come from

| Paper | Script | Output |
| --- | --- | --- |
| Section 4, table of L and J | `mult.py` | `results/mult.txt` |
| Section 4, halving against doubling | `val6.py` | `results/val6.txt` |
| Section 5.4, brute-force check on 1,120 histories | `ring.py` | `results/ring_selftest.txt` |
| Section 5.4, sampled against count | `val5.py` (m = 509), `val6.py` (m = 2029) | `results/val5.txt`, `results/val6.txt` |
| Section 6, ring parameter sets | `ring_opt.py` at 1.0, 2.0, 8.0 | `results/ring_opt_{1,2,8}x.txt` |
| Section 6, BGS-CC and the draft | `shrincs_search2.py` at 1.0, 8.0 | `results/shrincs_search2_{1,8}x.txt` |
| Section 6, all quoted figures | `final_nums.py` | `results/final_nums.txt` |

## Files

Core:

- `ring.py`: the construction, an exact counter of covered targets for a given history, and a
  brute-force check of that counter (`python3 ring.py`).
- `ring_exact.py`: the layer-by-layer coverage count of Section 5.
- `ring_mc.py`: plain sampling over signature histories.
- `ring_opt.py`: joint search over the ring and the hypertree. The default grid is the paper's.
  Environment variables: `SHARED`, `MARGIN`, `HMIN`, `HMAX`, `CS`, `GS`, `EMAX`, `NMAX`,
  `KLO`, `KHI`, `WIDTHS`, `NGV`, `PROCS`, `REUSE`. It writes a curve cache
  (`curves_cache_shared.pkl`) that `REUSE=1` reuses only when the actual widths,
  depth-code grid, sharing mode, truncation order (`NMAX`), chain-value limit
  (`NGV`), q-grid and cache version match. Legacy or incompatible caches are
  rebuilt. Budget, height, margin and worker-count changes do not invalidate
  the curves. Cache files are local trusted pickle data; do not load caches
  from untrusted sources.
- `shrincs_search.py`, `shrincs_search2.py`: searches over FORS, PORS+FP and BGS-CC bottom keys
  and over the hypertree. `ring_opt.py` uses their hypertree options.
- `compare.py`: exact BGS-CC coverage curve per bucket.
- `final_nums.py`: recomputes the figures quoted in the paper for the chosen sets.
- `mult.py`: the offset-multiplier measurements L and J.
- `ring_bound.py`, `BOUND.md`, `lean/`: work towards a provable coverage bound. `BOUND.md`
  says what the bound is, how it compares with the count, what is proved in Lean and what is
  not. It is not a certificate yet.
- `envelope.py`: a back-of-envelope estimate of the coverage, written independently of
  `ring_exact.py` as a sanity check. Per depth code it tabulates four block costs once; after
  that an estimate is a 2x2 matrix power. It is first order in q/m and drifts above the count
  as q/m grows (`results/envelope.txt`).

Development checks, kept for the record:

- `val5.py`, `val6.py`: count against sampling with one chain per node (the paper's design).
- `val2.py`, `val3.py`, `val_exact.py`: the same for the earlier variant with a chain per edge.
- `val4.py`: sampling with tripling and times-five offsets.
- `chk_win.py`, `chk_win2.py`, `chk_win3.py`: effect of the number of signatures tracked on the
  route, on earlier candidate parameter sets.
- `codes.py`: properties of fixed-sum depth codes.
- `ring_is.py`, `ring_run.py`, `conv.py`: importance sampling steered toward the target route.
  It supports only a chain per edge, and it did not converge at full size (`results/conv.txt`).
- `validate.py`, `check.py`: cross-checks of the search code against the SPHINCS-Parameters
  model.
- `ring-prior-art.md`: prior-art notes.

## Notes

- `Ring(...)` defaults to a chain per edge (`shared=False`); the paper's design is
  `shared=True`. `ring_opt.py` and `final_nums.py` use one chain per node.
- The layer-by-layer count does not depend on the offset schedule. It was validated against
  sampling with halving offsets.
- The count is approximate and is not a proof; see Sections 5 and 7 of the paper.


Cache compatibility regression tests: `python3 -m unittest -v test_curve_cache`.
These use real bounded RingExact calculations with serial workers and stub only
the external hypertree scoring dependency. They are not a full paper search.

## Licence

MIT; see [LICENSE](LICENSE).

## Batched coverage calculations

The optimizer evaluates many signature counts against the same transition matrices.
`RingExact.coverage_batch()` groups those independent calculations so SciPy traverses
those matrices fewer times. `ring_opt.curves()` uses it one width at a time. This makes
parameter research faster; it does not speed up signing or Bitcoin verification, change
the probability model, or establish stronger security.

The default maximum chunk is 32 cases. An array-size estimate reduces it for larger
models, targeting 8 MiB of dense working arrays per chunk; a single-case chunk uses the
existing scalar `coverage()` path. This is not a total memory limit: building the model
and storing its sparse matrices can use substantially more memory. Floating-point
summation order can differ, so comparisons use relative tolerance `2e-13` and zero
absolute tolerance rather than promising bit-for-bit identical curves. Cache layout
and the scalar API are unchanged.

Run the bounded numerical and dispatch-count checks:

    python3 -m unittest -v test_coverage_batch

For alternating-order, fresh-process measurements of complete curve generation,
including model construction and peak process RSS:

    SPHINCS_PARAMETERS=/path/to/SPHINCS-Parameters python3 benchmark_curves.py

The benchmark compares every generated table against the scalar path. It tests three
models, four widths, all 43 signature counts, and all group counts through `NGV=84`;
it is not a benchmark of the entire optimizer or the whole paper reproduction.
