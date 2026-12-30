module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Upstream Signatures for `arXiv:2612.29355v1` (`C05`)

Verbatim reproduction of the MIT-verified (`https://math.mit.edu/~drew/leopoldt/`)
declarations from `openai/math` (`0364b3e06d1c3b91010358658966a9ae79491f15`):
- `PadicComplex.IsLog`, `PadicComplex.log`, `PadicComplex.expRadius`
- `OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`
- `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`
- `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`

Also records Conjecture 4.1 (`WeakPadicSchanuel`) from Ryoji Shimizu,
*The pro-p anabelian geometry of number fields with a complex prime* (`arXiv:2612.29355v1`).
-/


@[expose] public section

noncomputable section

namespace PadicComplex

/-- The normalized `p`-adic logarithm takes products of nonzero elements to sums,
agrees with the usual series near `1`, and vanishes at `p` and `0`.
Matches `ComparatorChallenges/PadicLogarithms.lean` in `openai/math@0364b3e0` verbatim. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n + 1) / ((n : K) + 1)) (f (1 + x))

/-- The normalized `p`-adic logarithm on `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

/-- The radius of convergence `p ^ (-1 / (p - 1))` of the `p`-adic exponential. -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

end PadicComplex

namespace ProPAnabelian

open PadicComplex NormedSpace MvPolynomial

attribute [local instance 2000] Valued.completable

/-- Rational rank of a finite tuple, matching `PadicSchanuel.rationalRank` verbatim. -/
def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The algebraic numbers inside `ℂ_[p]`, matching `PadicLogarithms.cpAlg` verbatim. -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

/-- Verbatim signature of `OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`
(`openai/math@0364b3e0`, verified PASS at `https://math.mit.edu/~drew/leopoldt/`). -/
def PadicSchanuelStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]),
    (∀ i, ‖z i‖ < expRadius p) →
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)))

/-- Verbatim signature of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`
(`openai/math@0364b3e0`, verified PASS at `https://math.mit.edu/~drew/leopoldt/`). -/
def PadicLogarithmsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)

/-- Verbatim signature of `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`
(`openai/math@0364b3e0`, verified PASS at `https://math.mit.edu/~drew/leopoldt/`). -/
def PadicLogRelationIdealStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i) ^ m = (p : ℂ_[p]) ^ z}

/-- Conjecture 4.1 (`conj:schanuel`) of Shimizu (`arXiv:2612.29355v1`), the weak `p`-adic
Schanuel conjecture: rationally independent `p`-adic logarithms of nonzero algebraic numbers
in `ℂ_[p]` are algebraically independent over `ℚ`. -/
def WeakPadicSchanuel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent ℚ (log ∘ a)

/-- Strong form of Conjecture 4.1 over `cpAlg p` (algebraic closure of `ℚ` in `ℂ_[p]`)
for arbitrary finite tuples. -/
def StrongWeakPadicSchanuel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)

end ProPAnabelian
end
