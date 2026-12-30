import ProPAnabelian.Upstream
import ProPAnabelian.WeakPadicSchanuel
import ProPAnabelian.LogIndependence

/-!
# Pro-p Anabelian Geometry of Number Fields with a Complex Prime via p-adic Schanuel (`C05`)

Downstream formalization and unconditionalization bridge for Ryoji Shimizu,
*The pro-p anabelian geometry of number fields with a complex prime* (`arXiv:2612.29355v1`),
discharging its sole unproven hypothesis (Conjecture 4.1, `WeakPadicSchanuel`) via
OpenAI's MIT-verified `p`-adic logarithms and `p`-adic Schanuel theorems (`openai/math@0364b3e0`).

## Modules
- `ProPAnabelian.Upstream`: Verbatim upstream signatures from `openai/math` and Shimizu's
  Conjecture 4.1 (`WeakPadicSchanuel`).
- `ProPAnabelian.WeakPadicSchanuel`: Elimination of Conjecture 4.1 from
  `PadicLogarithmsStatement` (for all primes `p`) and exponential-disk algebraic independence
  directly from `PadicSchanuelStatement`.
- `ProPAnabelian.LogIndependence`: Full Mathlib formalization of Shimizu's Section 4
  transcendence & support core:
  - `log_linear_relation_of_norm_one_torsion`
  - `lemma_4_2_log_independence` (Shimizu Lemma 4.2 / `lem:log-independence`)
  - `lemma_4_3_degree_one_supports` (Shimizu Lemma 4.3 / `lem:degree-one-supports`)
-/
