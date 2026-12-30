module

public import ProPAnabelian.Upstream

/-!
# Elimination of Shimizu's Conjecture 4.1 (`WeakPadicSchanuel`)

Proves Conjecture 4.1 of Shimizu (`arXiv:2612.29355v1`) from both MIT-verified
`openai/math` upstream statements:
1. `weakPadicSchanuel_of_padicLogarithms`: derives `WeakPadicSchanuel p` (for all primes `p`)
   by scalar restriction from `PadicLogarithmsStatement`.
2. `algebraicIndependent_expDisk_of_padicSchanuel`: derives algebraic independence of
   `ℚ`-linearly independent elements `z_1, ..., z_m` on the `p`-adic exponential disk
   with algebraic exponentials directly from `PadicSchanuelStatement`.
-/


public section

noncomputable section

namespace ProPAnabelian

open PadicComplex NormedSpace MvPolynomial

/-- Restricting `AlgebraicIndependent` along an injective base field inclusion `ℚ → cpAlg p`. -/
theorem algebraicIndependent_rat_of_cpAlg {p : ℕ} [Fact p.Prime] {ι : Type*}
    {f : ι → ℂ_[p]} (h : AlgebraicIndependent (cpAlg p) f) :
    AlgebraicIndependent ℚ f := by
  rw [algebraicIndependent_iff] at h ⊢
  intro P hP
  have hmap : MvPolynomial.aeval (R := cpAlg p) f
      (MvPolynomial.map (algebraMap ℚ (cpAlg p)) P) = 0 := by
    simpa [MvPolynomial.aeval_map_algebraMap] using hP
  have h0 : MvPolynomial.map (algebraMap ℚ (cpAlg p)) P = 0 := h _ hmap
  exact MvPolynomial.map_injective (algebraMap ℚ (cpAlg p))
    (RingHom.injective (algebraMap ℚ (cpAlg p))) (by simpa using h0)

/-- Shimizu's Conjecture 4.1 (`WeakPadicSchanuel`) holds unconditionally for every prime `p`
from `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`. -/
theorem weakPadicSchanuel_of_padicLogarithms
    (hLog : PadicLogarithmsStatement) (p : ℕ) [Fact p.Prime] :
    WeakPadicSchanuel p := by
  intro m a ha_ne ha_alg hlin
  exact algebraicIndependent_rat_of_cpAlg (hLog p (Fin m) a ha_ne ha_alg hlin)

/-- Strengthened version of Conjecture 4.1 over `cpAlg p`. -/
theorem strongWeakPadicSchanuel_of_padicLogarithms
    (hLog : PadicLogarithmsStatement) (p : ℕ) [Fact p.Prime] :
    StrongWeakPadicSchanuel p := by
  intro m a ha_ne ha_alg hlin
  exact hLog p (Fin m) a ha_ne ha_alg hlin

/-- Any conditional theorem assuming Shimizu's Conjecture 4.1 for a prime `p`
(including Theorems A, B and Corollaries C, D, E of `arXiv:2612.29355v1`)
is discharged by `PadicLogarithmsStatement`. -/
theorem discharge_weakPadicSchanuel {P : Prop} (p : ℕ) [Fact p.Prime]
    (hLog : PadicLogarithmsStatement) (hCond : WeakPadicSchanuel p → P) : P :=
  hCond (weakPadicSchanuel_of_padicLogarithms hLog p)

/-- Simultaneous discharge for all primes `p` (e.g. Corollary E for maximal pronilpotent
extensions, which invokes Conjecture 4.1 for `p = 2` and every odd prime `ℓ`). -/
theorem discharge_weakPadicSchanuel_all_primes {P : Prop}
    (hLog : PadicLogarithmsStatement)
    (hCond : (∀ (p : ℕ) [Fact p.Prime], WeakPadicSchanuel p) → P) : P :=
  hCond (fun p _ => weakPadicSchanuel_of_padicLogarithms hLog p)

/-- Helper: every element of `IntermediateField.adjoin F s` is algebraic over `Algebra.adjoin F s`
(since it is a ratio of two elements of `Algebra.adjoin F s`). -/
private lemma isAlgebraic_adjoin_of_intermediateField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (s : Set E) (hKL : Algebra.IsAlgebraic (IntermediateField.adjoin F s) E) :
    Algebra.IsAlgebraic (Algebra.adjoin F s) E := by
  let K := IntermediateField.adjoin F s
  let R := Algebra.adjoin F s
  -- Every element `y ∈ K` is a ratio `num / den` of elements of `R`, hence satisfies `den * X - num = 0`.
  have hK_frac : ∀ y : K, ∃ num den : R, (den : E) ≠ 0 ∧ (y : E) * (den : E) = (num : E) := by
    let FracF : IntermediateField F E :=
      { carrier := {y : E | ∃ num den : R, (den : E) ≠ 0 ∧ y * (den : E) = (num : E)}
        mul_mem' := by
          rintro x y ⟨nx, dx, hdx, hxe⟩ ⟨ny, dy, hdy, hye⟩
          refine ⟨nx * ny, dx * dy, mul_ne_zero hdx hdy, ?_⟩
          push_cast; linear_combination dy * hxe * y + nx * hye
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨nx, dx, hdx, hxe⟩ ⟨ny, dy, hdy, hye⟩
          refine ⟨nx * dy + ny * dx, dx * dy, mul_ne_zero hdx hdy, ?_⟩
          push_cast; linear_combination dy * hxe + dx * hye
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro x ⟨nx, dx, hdx, hxe⟩
          by_cases hx : x = 0
          · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hnx : (nx : E) ≠ 0 := by rw [← hxe]; exact mul_ne_zero hx hdx
            refine ⟨dx, nx, hnx, ?_⟩
            rw [← hxe, inv_mul_cancel_left₀ hx]
        algebraMap_mem' := fun q => ⟨algebraMap F R q, 1, one_ne_zero, by simp⟩ }
    have hle : K ≤ FracF := by
      rw [IntermediateField.adjoin_le_iff]
      intro u hu
      exact ⟨⟨u, Algebra.subset_adjoin hu⟩, 1, one_ne_zero, by simp⟩
    intro y
    exact hle y.2
  let : Algebra R K :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin F s)).toRingHom.toAlgebra
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hRK : Algebra.IsAlgebraic R K := by
    refine ⟨fun y => ?_⟩
    obtain ⟨num, den, hden, heq⟩ := hK_frac y
    refine ⟨Polynomial.C den * Polynomial.X - Polynomial.C num, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun P : Polynomial R => P.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
      exact hden (congrArg Subtype.val hc)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      apply Subtype.ext
      change (den : E) * (y : E) - (num : E) = 0
      rw [mul_comm, heq, sub_self]
  exact Algebra.IsAlgebraic.trans R K E

/-- Direct derivation on the `p`-adic exponential disk from `PadicSchanuelStatement`:
if `z : Fin m → ℂ_[p]` satisfies `‖z i‖ < expRadius p`, each `exp (z i)` is algebraic over `ℚ`,
and `z` is `ℚ`-linearly independent, then `z` is algebraically independent over `ℚ`. -/
theorem algebraicIndependent_expDisk_of_padicSchanuel
    (hSch : PadicSchanuelStatement) (p : ℕ) [Fact p.Prime] (m : ℕ) (z : Fin m → ℂ_[p])
    (hz_norm : ∀ i, ‖z i‖ < expRadius p)
    (hexp_alg : ∀ i, IsAlgebraic ℚ (exp (z i)))
    (hlin : LinearIndependent ℚ z) :
    AlgebraicIndependent ℚ z := by
  let L := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))
  have htr : (m : Cardinal) ≤ Algebra.trdeg ℚ L := by
    have hrank : rationalRank z = m := by
      unfold rationalRank
      simpa using finrank_span_eq_card hlin
    simpa [hrank, L] using hSch p m z hz_norm
  let zL : Fin m → L := fun i =>
    ⟨z i, IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
  -- Every element of `L` is algebraic over `K := IntermediateField.adjoin ℚ (Set.range zL)`.
  have hL_alg_K : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range zL)) L := by
    let K := IntermediateField.adjoin ℚ (Set.range zL)
    let A : IntermediateField ℚ L :=
      { carrier := {x : L | IsAlgebraic K x}
        mul_mem' := fun hx hy => hx.mul hy
        one_mem' := isAlgebraic_one
        add_mem' := fun hx hy => hx.add hy
        zero_mem' := isAlgebraic_zero
        inv_mem' := fun _ hx => hx.inv
        algebraMap_mem' := fun q => by
          have : algebraMap ℚ L q = algebraMap K L (algebraMap ℚ K q) := rfl
          rw [this]; exact isAlgebraic_algebraMap _ }
    have hL_le : L ≤ A.map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨zL i, ?_, rfl⟩
        have hmem : zL i ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
        exact isAlgebraic_algebraMap (R := K) (A := L) ⟨zL i, hmem⟩
      · refine ⟨⟨exp (z i), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)⟩, ?_, rfl⟩
        have hq : IsAlgebraic ℚ
            (⟨exp (z i), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)⟩ : L) := by
          obtain ⟨P, hP_ne, hP_ev⟩ := hexp_alg i
          refine ⟨P, hP_ne, ?_⟩
          apply Subtype.ext
          have hhom : (Polynomial.aeval (⟨exp (z i), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)⟩ : L) P : ℂ_[p]) =
              Polynomial.aeval (exp (z i)) P := by
            rw [Polynomial.aeval_def, Polynomial.aeval_def]
            change L.val.toRingHom (Polynomial.eval₂ (algebraMap ℚ L) _ P) = _
            rw [Polynomial.hom_eval₂]
            rfl
          rw [hhom, hP_ev]
          rfl
        obtain ⟨P, hP_ne, hP_ev⟩ := hq
        refine ⟨P.map (algebraMap ℚ K), Polynomial.map_ne_zero hP_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap K L).comp (algebraMap ℚ K) = algebraMap ℚ L := rfl
        rw [hcomp]
        exact hP_ev
    refine ⟨fun x => ?_⟩
    obtain ⟨w, hw, hweq⟩ := hL_le x.2
    exact (Subtype.ext hweq : w = x) ▸ hw
  have hL_alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range zL)) L :=
    isAlgebraic_adjoin_of_intermediateField (Set.range zL) hL_alg_K
  have htb : IsTranscendenceBasis ℚ zL :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ zL (by simpa using htr)
  exact htb.1.map' (f := L.val) L.val.injective

end ProPAnabelian
end
