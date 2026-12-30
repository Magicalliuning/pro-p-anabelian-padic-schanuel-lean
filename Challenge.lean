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
# Palomar Challenge: Pro-p Anabelian Geometry via p-adic Schanuel (`arXiv:2612.29355v1`, `C05`)
-/

@[expose] public section

noncomputable section

namespace PadicComplex

structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n + 1) / ((n : K) + 1)) (f (1 + x))

def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

end PadicComplex

namespace ProPAnabelian

open PadicComplex NormedSpace MvPolynomial NumberField IsDedekindDomain

attribute [local instance 2000] Valued.completable

def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

def PadicSchanuelStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]),
    (∀ i, ‖z i‖ < expRadius p) →
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)))

def PadicLogarithmsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)

def PadicLogRelationIdealStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i) ^ m = (p : ℂ_[p]) ^ z}

def WeakPadicSchanuel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent ℚ (log ∘ a)

def StrongWeakPadicSchanuel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)

theorem weakPadicSchanuel_of_padicLogarithms
    (hLog : PadicLogarithmsStatement) (p : ℕ) [Fact p.Prime] :
    WeakPadicSchanuel p := by
  sorry

theorem algebraicIndependent_expDisk_of_padicSchanuel
    (hSch : PadicSchanuelStatement) (p : ℕ) [Fact p.Prime] (m : ℕ) (z : Fin m → ℂ_[p])
    (hz_norm : ∀ i, ‖z i‖ < expRadius p)
    (hexp_alg : ∀ i, IsAlgebraic ℚ (exp (z i)))
    (hlin : LinearIndependent ℚ z) :
    AlgebraicIndependent ℚ z := by
  sorry

theorem log_linear_relation_of_norm_one_torsion
    (hRel : PadicLogRelationIdealStatement) (p : ℕ) [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℂ_[p])
    (hc_norm : ∀ u, ‖c u‖ = 1) (hc_alg : ∀ u, IsAlgebraic ℚ (c u))
    (r : ι → ℤ) (hsum : ∑ u : ι, (r u : ℂ_[p]) * log (c u) = 0) :
    ∃ M : ℕ, 0 < M ∧ (∏ u : ι, c u ^ r u) ^ M = 1 := by
  sorry

theorem lemma_4_2_log_independence
    (hLog : PadicLogarithmsStatement) (hRel : PadicLogRelationIdealStatement)
    (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [NumberField F] (ι : F →+* ℂ_[p])
    (m n : ℕ) (a : Fin m → F) (b : Fin n → F)
    (ha_unit : ∀ i, ‖ι (a i)‖ = 1)
    (hb_unit : ∀ k, ‖ι (b k)‖ = 1)
    (hsep : ∀ i : Fin m, ∃ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (a i) ≠ 1 ∧
      (∀ j : Fin m, j ≠ i → w.valuation F (a j) = 1) ∧
      (∀ k : Fin n, w.valuation F (b k) = 1)) :
    AlgebraicIndependent
      (IntermediateField.adjoin ℚ (Set.range (log ∘ ι ∘ b)))
      (log ∘ ι ∘ a) := by
  sorry

theorem lemma_4_3_degree_one_supports
    {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    {q : ℕ} (_hq_prime : q.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hq_mem : (q : 𝓞 K) ∈ v.asIdeal)
    (hf : ∀ x : 𝓞 K, ∃ c : ℤ, x - (c : 𝓞 K) ∈ v.asIdeal)
    (hq_not_sq : (q : 𝓞 K) ∉ v.asIdeal ^ 2)
    (a : 𝓞 K) (s : ℕ) (hs : 0 < s) (ha_ideal : Ideal.span {a} = v.asIdeal ^ s) :
    (∀ (τ : K →ₐ[ℚ] F) (w : HeightOneSpectrum (𝓞 F)),
      w.valuation F (τ (a : K)) ≠ 1 → (q : 𝓞 F) ∈ w.asIdeal) ∧
    (∀ (τ : K →ₐ[ℚ] F), ∃ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (τ (a : K)) ≠ 1) ∧
    (∀ (τ₁ τ₂ : K →ₐ[ℚ] F) (w : HeightOneSpectrum (𝓞 F)),
      w.valuation F (τ₁ (a : K)) ≠ 1 → w.valuation F (τ₂ (a : K)) ≠ 1 → τ₁ = τ₂) := by
  sorry

end ProPAnabelian

end

end
