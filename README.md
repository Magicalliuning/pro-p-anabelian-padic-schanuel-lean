# Pro-p Anabelian Geometry of Number Fields with a Complex Prime via p-adic Schanuel (`C05`)

Lean 4 (`v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) formalization and unconditionalization bridge for:

- **Target paper**: Ryoji Shimizu, *The pro-$p$ anabelian geometry of number fields with a complex prime* (`arXiv:2612.29355v1`, December 2026).
- **Upstream verification**: `openai/math` (`0364b3e06d1c3b91010358658966a9ae79491f15`), independently audited PASS at [`https://math.mit.edu/~drew/leopoldt/`](https://math.mit.edu/~drew/leopoldt/).

## What Is Formally Proved in Lean 4

Following the [`~drew/bridges/`](https://math.mit.edu/~drew/bridges/) convention, `ProPAnabelian/Upstream.lean` states the verbatim MIT-verified upstream signatures (`PadicLogarithms.algebraicIndependent_logarithms`, `PadicLogarithms.logarithmRelationIdeal`, `PadicSchanuel.trdeg_ge_rationalRank`) as explicit `Prop` hypotheses (zero custom `axiom`s, zero `sorry`, zero `admit`, zero `native_decide`).

1. **`ProPAnabelian.weakPadicSchanuel_of_padicLogarithms`**: Eliminates Shimizu's sole unproven hypothesis (Conjecture 4.1, `WeakPadicSchanuel p`) for every prime `p` by scalar restriction from `PadicLogarithmsStatement`.
2. **`ProPAnabelian.algebraicIndependent_expDisk_of_padicSchanuel`**: Direct transcendence-basis proof on the `p`-adic exponential disk from `PadicSchanuelStatement`.
3. **`ProPAnabelian.log_linear_relation_of_norm_one_torsion`**: Purely algebraic proof from `PadicLogRelationIdealStatement` that any integral linear relation among `p`-adic logarithms of algebraic numbers of unit `p`-adic norm forces the multiplicative combination to be a root of unity.
4. **`ProPAnabelian.lemma_4_2_log_independence`** (**Shimizu, Lemma 4.2 / `lem:log-independence`**): Full Mathlib proof for arbitrary number fields `F`, embeddings `ι : F →+* ℂ_[p]`, and unit-norm elements separated by finite places `w_i : HeightOneSpectrum (𝓞 F)`.
5. **`ProPAnabelian.lemma_4_3_degree_one_supports`** (**Shimizu, Lemma 4.3 / `lem:degree-one-supports`**): Full Dedekind-domain proof that for a degree-1 unramified prime `v` above `q` and `(a) = v^s` (`s > 0`), the conjugates `τ(a)` have nonempty, pairwise disjoint supports in `F`, all lying over `q`.

## Scope & Honesty Boundary

- Shimizu's `arXiv:2612.29355v1` uses Conjecture 4.1 exclusively in Section 4 to recover residue characteristics from `p`-adic logarithms. That entire Section 4 transcendence and support machinery (Conjecture 4.1 elimination, Lemma 4.2, Lemma 4.3) is formalized and kernel-verified here.
- The remaining algebraic number theory of Sections 1–3 and 5 (Demuškin subgroups, local class field theory, and Neukirch–Uchida reconstruction) is unconditional in Shimizu's paper and is not re-formalized from scratch in Mathlib; `discharge_weakPadicSchanuel` / `discharge_weakPadicSchanuel_all_primes` record the exact logical elimination of Conjecture 4.1 for Theorems A–B and Corollaries C–E.

## Verification

Run `./replay.sh` (or `lake build ProPAnabelian Audit && lake env lean -DwarningAsError=true Audit.lean`). All main theorems pass `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
