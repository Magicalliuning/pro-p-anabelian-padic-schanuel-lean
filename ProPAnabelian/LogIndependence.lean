module

public import ProPAnabelian.WeakPadicSchanuel
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Shimizu's Section 4 Lemmas (`arXiv:2612.29355v1`)

Full Lean 4 formalization of the transcendence and support lemmas of Section 4 of
Ryoji Shimizu, *The pro-p anabelian geometry of number fields with a complex prime*:

1. `log_linear_relation_of_norm_one_torsion`:
   For algebraic elements `c_u ∈ ℂ_[p]` of unit `p`-adic norm (`‖c u‖ = 1`), any integral
   linear relation `∑ r_u log_p(c_u) = 0` forces `∏ c_u ^ r_u` to be a root of unity,
   proved purely algebraically from `PadicLogRelationIdealStatement`.
2. `lemma_4_2_log_independence` (Shimizu, Lemma 4.2 / `lem:log-independence`):
   For units `a_1, ..., a_m, b_1, ..., b_n ∈ Fˣ` at the prime induced by `ι : F →+* ℂ_[p]`,
   if each `a_i` has a separating finite place `w_i` of `F` not in the support of any `a_j` (`j ≠ i`)
   or `b_k`, then `log_p(ι(a_1)), ..., log_p(ι(a_m))` are algebraically independent over
   `E = ℚ(log_p(ι(b_1)), ..., log_p(ι(b_n)))`.
3. `lemma_4_3_degree_one_supports` (Shimizu, Lemma 4.3 / `lem:degree-one-supports`):
   For a degree-1 prime `v` of `K` above `q` and `(a) = v^s` (`s > 0`), the conjugates
   `τ(a)` for distinct embeddings `τ : K →ₐ[ℚ] F` have nonempty, pairwise disjoint supports
   in `F`, all lying above `q`.
-/


public section

noncomputable section

namespace ProPAnabelian

open PadicComplex MvPolynomial NumberField IsDedekindDomain

/-- Every field of characteristic zero admits a `ℚ`-linear functional mapping `1 ↦ 1`. -/
private lemma exists_rat_proj_one (K : Type*) [Field K] [CharZero K] :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 := by
  let S : Submodule ℚ K := Submodule.span ℚ {(1 : K)}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let projS : K →ₗ[ℚ] S := Submodule.projectionOnto S T hST
  have h1S : (1 : K) ∈ S := Submodule.subset_span (Set.mem_singleton 1)
  let e : ℚ ≃ₗ[ℚ] S := LinearEquiv.ofBijective
    { toFun := fun q => ⟨q • (1 : K), Submodule.smul_mem S q h1S⟩
      map_add' := fun q₁ q₂ => Subtype.ext (add_smul q₁ q₂ (1 : K))
      map_smul' := fun r q => Subtype.ext (mul_smul r q (1 : K)) }
    ⟨fun q₁ q₂ h => by
        have h1 : (q₁ : K) = (q₂ : K) := by
          simpa [Rat.smul_def] using congrArg Subtype.val h
        exact Rat.cast_injective h1,
     fun ⟨x, hx⟩ => by
        rw [Submodule.mem_span_singleton] at hx
        obtain ⟨q, rfl⟩ := hx
        exact ⟨q, rfl⟩⟩
  refine ⟨e.symm.toLinearMap.comp projS, ?_⟩
  have hproj1 : projS 1 = ⟨1, h1S⟩ := Submodule.projectionOnto_apply_left hST ⟨1, h1S⟩
  simp only [LinearMap.comp_apply, hproj1, LinearEquiv.coe_coe]
  have he1 : e 1 = ⟨1, h1S⟩ := Subtype.ext (one_smul ℚ (1 : K))
  rw [← he1, e.symm_apply_apply]

/-- In `ℂ_[p]`, if `‖(p : ℂ_[p]) ^ z‖ = 1` for `z : ℤ`, then `z = 0`. -/
private lemma padic_prime_zpow_norm_eq_one {p : ℕ} [Fact p.Prime] {z : ℤ}
    (h : ‖(p : ℂ_[p]) ^ z‖ = 1) : z = 0 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hnorm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have h1 : (p : ℂ_[p]) = ((p : PadicAlgCl p) : ℂ_[p]) := by simp
    have h2 : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
    rw [h1, PadicComplex.norm_extends, h2, PadicAlgCl.norm_extends, Padic.norm_p]
  rw [norm_zpow, hnorm_p, inv_zpow, ← zpow_neg] at h
  by_contra hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hneg : (0 : ℤ) < -z := neg_pos.mpr hlt
    have : (1 : ℝ) < (p : ℝ) ^ (-z) := one_lt_zpow₀ hp_gt1 hneg
    linarith
  · have hneg : -z < 0 := neg_lt_zero.mpr hgt
    have : (p : ℝ) ^ (-z) < 1 := zpow_lt_one_of_neg₀ hp_gt1 hneg
    linarith

/-- Coefficient of `X u` in a product `Q * P` when `P.coeff 0 = 0`. -/
private lemma coeff_single_mul_of_coeff_zero {ι R : Type*} [CommRing R] [DecidableEq ι]
    (Q P : MvPolynomial ι R) (hP0 : P.coeff 0 = 0) (u : ι) :
    (Q * P).coeff (Finsupp.single u 1) = Q.coeff 0 * P.coeff (Finsupp.single u 1) := by
  rw [coeff_mul]
  have hanti : Finset.antidiagonal (Finsupp.single u (1 : ℕ)) =
      {(0, Finsupp.single u 1), (Finsupp.single u 1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hab
      have hu1 : a u + b u = 1 := by
        have := congrArg (fun g => g u) hab
        simpa using this
      have hother : ∀ v ≠ u, a v = 0 ∧ b v = 0 := by
        intro v hv
        have := congrArg (fun g => g v) hab
        simp [Finsupp.single_eq_of_ne hv] at this
        exact this
      rcases (by omega : (a u = 0 ∧ b u = 1) ∨ (a u = 1 ∧ b u = 0)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        constructor <;> ext v
        · by_cases hv : v = u
          · subst hv; simpa using ha
          · simp [(hother v hv).1]
        · by_cases hv : v = u
          · subst hv; simpa using hb
          · simp [Finsupp.single_eq_of_ne hv, (hother v hv).2]
      · right
        constructor <;> ext v
        · by_cases hv : v = u
          · subst hv; simpa using ha
          · simp [Finsupp.single_eq_of_ne hv, (hother v hv).1]
        · by_cases hv : v = u
          · subst hv; simpa using hb
          · simp [(hother v hv).2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hanti, Finset.sum_pair]
  · simp [hP0]
  · intro h
    have := congrArg (fun x => x.1 u) h
    simp at this

/-- Purely algebraic deduction from `PadicLogRelationIdealStatement`:
if `c : ι → ℂ_[p]` are algebraic numbers of unit `p`-adic norm (`‖c u‖ = 1`),
and `∑ u, r u * log (c u) = 0` for `r : ι → ℤ`, then `∏ u, c u ^ r u` is a root of unity. -/
theorem log_linear_relation_of_norm_one_torsion
    (hRel : PadicLogRelationIdealStatement) (p : ℕ) [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℂ_[p])
    (hc_norm : ∀ u, ‖c u‖ = 1) (hc_alg : ∀ u, IsAlgebraic ℚ (c u))
    (r : ι → ℤ) (hsum : ∑ u : ι, (r u : ℂ_[p]) * log (c u) = 0) :
    ∃ M : ℕ, 0 < M ∧ (∏ u : ι, c u ^ r u) ^ M = 1 := by
  have hc_ne : ∀ u, c u ≠ 0 := fun u hu => by
    have := hc_norm u
    simp [hu] at this
  let Lr : MvPolynomial ι (cpAlg p) :=
    ∑ u : ι, (r u : MvPolynomial ι (cpAlg p)) * X u
  have hLr_ker : Lr ∈ RingHom.ker (aeval (R := cpAlg p) (log ∘ c)) := by
    rw [RingHom.mem_ker]
    simp only [Lr, map_sum, map_mul, map_intCast, aeval_X, Function.comp_apply]
    exact hsum
  rw [hRel p ι c hc_ne hc_alg] at hLr_ker
  -- Step 1: By `Submodule.span_induction` on `Ideal.span S`, every element of the kernel ideal
  -- has zero constant term and linear part in the `cpAlg p`-span of torsion exponent vectors.
  let T_alg : Set (ι → cpAlg p) :=
    {v | ∃ n : ι → ℤ, (∀ u, v u = (n u : cpAlg p)) ∧
      ∃ m : ℕ, 0 < m ∧ (∏ u : ι, c u ^ n u) ^ m = 1}
  let V_alg : Submodule (cpAlg p) (ι → cpAlg p) := Submodule.span (cpAlg p) T_alg
  have hlin_in_Valg : ∀ P ∈ Ideal.span {A : MvPolynomial ι (cpAlg p) |
      ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, c i ^ n i) ^ m = (p : ℂ_[p]) ^ z},
      P.coeff 0 = 0 ∧ (fun u => P.coeff (Finsupp.single u 1)) ∈ V_alg := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro A ⟨n, rfl, m, hm_pos, z, hz_eq⟩
      have hz0 : z = 0 := by
        apply padic_prime_zpow_norm_eq_one (p := p)
        rw [← hz_eq, norm_pow, norm_prod]
        simp [norm_zpow, hc_norm]
      subst hz0
      constructor
      · simp only [coeff_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show (n i : MvPolynomial ι (cpAlg p)) = C (n i : cpAlg p) by simp,
          coeff_C_mul, coeff_X]
        have : ¬ (Finsupp.single i (1 : ℕ) = 0) := fun h => by
          have := congrArg (fun g => g i) h; simp at this
        simp [this]
      · refine Submodule.subset_span ⟨n, ?_, m, hm_pos, by simpa using hz_eq⟩
        intro u
        simp only [coeff_sum]
        rw [Finset.sum_eq_single u]
        · rw [show (n u : MvPolynomial ι (cpAlg p)) = C (n u : cpAlg p) by simp,
            coeff_C_mul, coeff_X]
          simp
        · intro v _ hvu
          rw [show (n v : MvPolynomial ι (cpAlg p)) = C (n v : cpAlg p) by simp,
            coeff_C_mul, coeff_X]
          have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single u 1 := fun h => by
            have h1 := congrArg (fun g => g v) h
            simp [Finsupp.single_eq_of_ne hvu] at h1
          simp [hne]
        · intro hu; exact absurd (Finset.mem_univ u) hu
    · exact ⟨by simp, by change (0 : ι → cpAlg p) ∈ V_alg; exact V_alg.zero_mem⟩
    · rintro P₁ P₂ _ _ ⟨h0₁, hv₁⟩ ⟨h0₂, hv₂⟩
      refine ⟨by simp [h0₁, h0₂], ?_⟩
      have : (fun u => (P₁ + P₂).coeff (Finsupp.single u 1)) =
          (fun u => P₁.coeff (Finsupp.single u 1)) + (fun u => P₂.coeff (Finsupp.single u 1)) := by
        ext u; simp
      rw [this]
      exact V_alg.add_mem hv₁ hv₂
    · rintro Q P _ ⟨hP0, hvP⟩
      refine ⟨?_, ?_⟩
      · simp only [smul_eq_mul]
        rw [coeff_mul]
        simp [hP0]
      · have : (fun u => (Q • P).coeff (Finsupp.single u 1)) =
            (Q.coeff 0) • (fun u => P.coeff (Finsupp.single u 1)) := by
          funext u
          change (Q * P).coeff (Finsupp.single u 1) = Q.coeff 0 * P.coeff (Finsupp.single u 1)
          exact coeff_single_mul_of_coeff_zero Q P hP0 u
        rw [this]
        exact V_alg.smul_mem (Q.coeff 0) hvP
  have hLr_in_Valg : (fun u => (r u : cpAlg p)) ∈ V_alg := by
    have h := (hlin_in_Valg Lr hLr_ker).2
    have hcoeff_Lr : (fun u => Lr.coeff (Finsupp.single u 1)) = (fun u => (r u : cpAlg p)) := by
      ext u
      simp only [Lr, coeff_sum]
      rw [Finset.sum_eq_single u]
      · rw [show (r u : MvPolynomial ι (cpAlg p)) = C (r u : cpAlg p) by simp,
          coeff_C_mul, coeff_X]
        simp
      · intro v _ hvu
        rw [show (r v : MvPolynomial ι (cpAlg p)) = C (r v : cpAlg p) by simp,
          coeff_C_mul, coeff_X]
        have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single u 1 := fun h => by
          have h1 := congrArg (fun g => g v) h
          simp [Finsupp.single_eq_of_ne hvu] at h1
        simp [hne]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rwa [hcoeff_Lr] at h
  -- Step 2: Project `V_alg` down to `ℚ`-span `V_rat` via ANY `ℚ`-linear functional `φ : cpAlg p →ₗ[ℚ] ℚ`.
  let T_rat : Set (ι → ℚ) :=
    {w | ∃ n : ι → ℤ, (∀ u, w u = (n u : ℚ)) ∧
      ∃ m : ℕ, 0 < m ∧ (∏ u : ι, c u ^ n u) ^ m = 1}
  let V_rat : Submodule ℚ (ι → ℚ) := Submodule.span ℚ T_rat
  have hproj_Vrat : ∀ v ∈ V_alg, ∀ φ : cpAlg p →ₗ[ℚ] ℚ, (fun u => φ (v u)) ∈ V_rat := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro v ⟨n, hvn, m, hm_pos, hm_eq⟩ φ
      have hvec : (fun u => φ (v u)) = (φ 1) • (fun u => (n u : ℚ)) := by
        ext u
        rw [hvn u, Pi.smul_apply, smul_eq_mul]
        have : (n u : cpAlg p) = (n u : ℚ) • (1 : cpAlg p) := by simp
        rw [this, map_smul, smul_eq_mul, mul_comm]
      rw [hvec]
      exact V_rat.smul_mem (φ 1) (Submodule.subset_span ⟨n, fun _ => rfl, m, hm_pos, hm_eq⟩)
    · intro φ
      change (fun _ => φ 0) ∈ V_rat
      simp only [map_zero]
      exact V_rat.zero_mem
    · intro v₁ v₂ _ _ ih₁ ih₂ φ
      have : (fun u => φ ((v₁ + v₂) u)) = (fun u => φ (v₁ u)) + (fun u => φ (v₂ u)) := by
        ext u; simp
      rw [this]
      exact V_rat.add_mem (ih₁ φ) (ih₂ φ)
    · intro a v _ ih φ
      exact ih (φ.comp (LinearMap.mulLeft ℚ a))
  obtain ⟨φ, hφ1⟩ := exists_rat_proj_one (cpAlg p)
  have hr_in_Vrat : (fun u => (r u : ℚ)) ∈ V_rat := by
    have h := hproj_Vrat _ hLr_in_Valg φ
    have heq : (fun u => φ (r u : cpAlg p)) = (fun u => (r u : ℚ)) := by
      ext u
      have : (r u : cpAlg p) = (r u : ℚ) • (1 : cpAlg p) := by simp
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    rwa [heq] at h
  -- Step 3: Every `w ∈ V_rat` clears denominators to an integer torsion exponent vector.
  have hclear_Vrat : ∀ w ∈ V_rat, ∃ (D : ℕ) (n : ι → ℤ) (M : ℕ),
      0 < D ∧ 0 < M ∧ (∀ u, (n u : ℚ) = (D : ℚ) * w u) ∧ (∏ u : ι, c u ^ n u) ^ M = 1 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro w ⟨n, hwn, m, hm_pos, hm_eq⟩
      exact ⟨1, n, m, one_pos, hm_pos, fun u => by simp [hwn u], hm_eq⟩
    · exact ⟨1, 0, 1, one_pos, one_pos, fun _ => by simp, by
        simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_pow]⟩
    · rintro w₁ w₂ _ _ ⟨D₁, n₁, M₁, hD₁, hM₁, hn₁, heq₁⟩ ⟨D₂, n₂, M₂, hD₂, hM₂, hn₂, heq₂⟩
      refine ⟨D₁ * D₂, fun u => (D₂ : ℤ) * n₁ u + (D₁ : ℤ) * n₂ u, M₁ * M₂,
        Nat.mul_pos hD₁ hD₂, Nat.mul_pos hM₁ hM₂, ?_, ?_⟩
      · intro u
        simp only [Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        rw [hn₁ u, hn₂ u]; ring
      · have hsplit : (∏ u : ι, c u ^ ((D₂ : ℤ) * n₁ u + (D₁ : ℤ) * n₂ u)) =
            (∏ u : ι, c u ^ n₁ u) ^ D₂ * (∏ u : ι, c u ^ n₂ u) ^ D₁ := by
          simp_rw [zpow_add₀ (hc_ne _), Finset.prod_mul_distrib, ← Finset.prod_pow]
          congr 1 <;> refine Finset.prod_congr rfl fun u _ => by
            rw [← zpow_natCast, ← zpow_mul, mul_comm]
        rw [hsplit, mul_pow, ← pow_mul, ← pow_mul]
        have h1 : ((∏ u : ι, c u ^ n₁ u) ^ (D₂ * (M₁ * M₂))) = 1 := by
          rw [show D₂ * (M₁ * M₂) = M₁ * (D₂ * M₂) by ring, pow_mul, heq₁, one_pow]
        have h2 : ((∏ u : ι, c u ^ n₂ u) ^ (D₁ * (M₁ * M₂))) = 1 := by
          rw [show D₁ * (M₁ * M₂) = M₂ * (D₁ * M₁) by ring, pow_mul, heq₂, one_pow]
        rw [h1, h2, mul_one]
    · rintro q w _ ⟨D, n, M, hD, hM, hn, heq⟩
      refine ⟨q.den * D, fun u => q.num * n u, M, Nat.mul_pos q.pos hD, hM, ?_, ?_⟩
      · intro u
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Nat.cast_mul]
        rw [hn u]
        have hq : (q.num : ℚ) = (q.den : ℚ) * q := by rw [mul_comm, Rat.mul_den_eq_num]
        rw [hq]; ring
      · have hsplit : (∏ u : ι, c u ^ (q.num * n u)) ^ M =
            ((∏ u : ι, c u ^ n u) ^ M) ^ q.num := by
          calc (∏ u : ι, c u ^ (q.num * n u)) ^ M
              = ∏ u : ι, (c u ^ (q.num * n u)) ^ M := (Finset.prod_pow _ _ _).symm
            _ = ∏ u : ι, ((c u ^ n u) ^ M) ^ q.num := Finset.prod_congr rfl fun u _ => by
                  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul]
                  congr 1; ring
            _ = ((∏ u : ι, c u ^ n u) ^ M) ^ q.num := by
                  rw [Finset.prod_zpow, Finset.prod_pow]
        rw [hsplit, heq, one_zpow]
  obtain ⟨D, n, M, hD, hM, hn, heq⟩ := hclear_Vrat _ hr_in_Vrat
  have hn_eq : ∀ u, n u = (D : ℤ) * r u := fun u => by
    apply Int.cast_injective (α := ℚ)
    simpa [Int.cast_mul, Int.cast_natCast] using hn u
  refine ⟨D * M, Nat.mul_pos hD hM, ?_⟩
  have hpow : (∏ u : ι, c u ^ r u) ^ (D * M) = (∏ u : ι, c u ^ n u) ^ M := by
    rw [pow_mul, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [hn_eq u, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [hpow, heq]

/-- If `Sum.elim f g` is algebraically independent over `ℚ`, then `f` is algebraically
independent over the intermediate field `ℚ(range g)`. -/
theorem algebraicIndependent_over_adjoin {α β L : Type*} [Field L] [CharZero L]
    {f : α → L} {g : β → L}
    (hfg : AlgebraicIndependent ℚ (Sum.elim f g)) :
    AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range g)) f := by
  classical
  let E := IntermediateField.adjoin ℚ (Set.range g)
  let R := Algebra.adjoin ℚ (Set.range g)
  have hE_frac : ∀ x : E, ∃ num den : R, (den : L) ≠ 0 ∧ (x : L) * (den : L) = (num : L) := by
    let F : IntermediateField ℚ L :=
      { carrier := {y : L | ∃ num den : R, (den : L) ≠ 0 ∧ y * (den : L) = (num : L)}
        mul_mem' := by
          rintro x y ⟨nx, dx, hdx, hxe⟩ ⟨ny, dy, hdy, hye⟩
          refine ⟨nx * ny, dx * dy, mul_ne_zero hdx hdy, ?_⟩
          push_cast
          calc (x * y) * ((dx : L) * (dy : L)) = (x * dx) * (y * dy) := by ring
            _ = (nx : L) * (ny : L) := by rw [hxe, hye]
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨nx, dx, hdx, hxe⟩ ⟨ny, dy, hdy, hye⟩
          refine ⟨nx * dy + ny * dx, dx * dy, mul_ne_zero hdx hdy, ?_⟩
          push_cast
          calc (x + y) * ((dx : L) * (dy : L)) = (x * dx) * dy + (y * dy) * dx := by ring
            _ = (nx : L) * dy + (ny : L) * dx := by rw [hxe, hye]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro x ⟨nx, dx, hdx, hxe⟩
          by_cases hx : x = 0
          · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hnx : (nx : L) ≠ 0 := by rw [← hxe]; exact mul_ne_zero hx hdx
            refine ⟨dx, nx, hnx, ?_⟩
            rw [← hxe, inv_mul_cancel_left₀ hx]
        algebraMap_mem' := fun q => ⟨algebraMap ℚ R q, 1, one_ne_zero, by simp⟩ }
    have hEF : E ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨j, rfl⟩
      exact ⟨⟨g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, 1, one_ne_zero, by simp⟩
    intro x
    exact hEF x.2
  have hR_range : ∀ y : R, ∃ Q : MvPolynomial β ℚ, MvPolynomial.aeval g Q = (y : L) := by
    intro y
    have hy : (y : L) ∈ (MvPolynomial.aeval (R := ℚ) g).range := by
      rw [MvPolynomial.aeval_range]
      exact y.2
    exact hy
  rw [algebraicIndependent_iff] at hfg ⊢
  intro P hP
  choose num_fn den_fn hden_ne hmul_eq using fun m => hE_frac (P.coeff m)
  let D : R := ∏ m ∈ P.support, den_fn m
  have hD_coe : (D : L) = ∏ m ∈ P.support, (den_fn m : L) := map_prod R.val _ _
  have hD_ne : (D : L) ≠ 0 := by
    rw [hD_coe]
    exact Finset.prod_ne_zero_iff.mpr fun m _ => hden_ne m
  have hDP_coeff : ∀ m ∈ P.support,
      ∃ r_m : R, (D : L) * (P.coeff m : L) = (r_m : L) := by
    intro m hm
    refine ⟨num_fn m * ∏ m' ∈ P.support.erase m, den_fn m', ?_⟩
    have hD_split : (D : L) = (den_fn m : L) * ∏ m' ∈ P.support.erase m, (den_fn m' : L) := by
      rw [hD_coe]
      exact (Finset.mul_prod_erase P.support (fun m' => (den_fn m' : L)) hm).symm
    have hprod_coe : ((∏ m' ∈ P.support.erase m, den_fn m' : R) : L) =
        ∏ m' ∈ P.support.erase m, (den_fn m' : L) := by
      change R.val (∏ m' ∈ P.support.erase m, den_fn m') = _
      exact map_prod R.val _ _
    rw [hD_split, Subalgebra.coe_mul, hprod_coe]
    calc
      ((den_fn m : L) * ∏ m' ∈ P.support.erase m, (den_fn m' : L)) * (P.coeff m : L)
          = ((P.coeff m : L) * (den_fn m : L)) * ∏ m' ∈ P.support.erase m, (den_fn m' : L) := by
            ring
      _ = (num_fn m : L) * ∏ m' ∈ P.support.erase m, (den_fn m' : L) := by
            rw [hmul_eq m]
  have hlift : ∀ m : α →₀ ℕ, ∃ Q : MvPolynomial β ℚ,
      MvPolynomial.aeval g Q = (D : L) * (P.coeff m : L) := by
    intro m
    by_cases hm : m ∈ P.support
    · obtain ⟨r_m, hr_m⟩ := hDP_coeff m hm
      obtain ⟨Q, hQ⟩ := hR_range r_m
      exact ⟨Q, hQ.trans hr_m.symm⟩
    · refine ⟨0, ?_⟩
      have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      simp [h0]
  choose Q_fn hQ_eval using hlift
  let P' : MvPolynomial α (MvPolynomial β ℚ) :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (Q_fn m)
  let Φ : MvPolynomial (α ⊕ β) ℚ := (MvPolynomial.sumAlgEquiv ℚ α β).symm P'
  have hΦ_eval : MvPolynomial.aeval (Sum.elim f g) Φ = 0 := by
    have hsum_eval : ∀ (R₀ : MvPolynomial α (MvPolynomial β ℚ)),
        MvPolynomial.aeval (Sum.elim f g) ((MvPolynomial.sumAlgEquiv ℚ α β).symm R₀) =
          MvPolynomial.eval₂ (MvPolynomial.aeval g).toRingHom f R₀ := by
      intro R₀
      induction R₀ using MvPolynomial.induction_on with
      | C q =>
        rw [MvPolynomial.eval₂_C]
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
        | mul_X p₁ b hp₁ =>
          rw [map_mul, map_mul, map_mul, map_mul, hp₁]
          congr 1
          simp [MvPolynomial.sumAlgEquiv_symm_C_X]
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | mul_X p₁ a hp₁ =>
        rw [map_mul, map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp₁]
        congr 1
        simp [MvPolynomial.sumAlgEquiv_symm_X]
    rw [hsum_eval P']
    have heval_P' : MvPolynomial.eval₂ (MvPolynomial.aeval g).toRingHom f P' =
        ∑ m ∈ P.support, (D : L) * (P.coeff m : L) * m.prod (fun a k => f a ^ k) := by
      simp only [P', MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      refine Finset.sum_congr rfl fun m _ => ?_
      change MvPolynomial.aeval g (Q_fn m) * _ = _
      rw [hQ_eval m]
    rw [heval_P']
    have hfactor : ∑ m ∈ P.support, (D : L) * (P.coeff m : L) * m.prod (fun a k => f a ^ k) =
        (D : L) * MvPolynomial.aeval f P := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (D : L) * (P.coeff m : L) * (∏ i ∈ m.support, f i ^ m i) =
          (D : L) * ((P.coeff m : L) * (∏ i ∈ m.support, f i ^ m i))
      ring
    rw [hfactor, hP, mul_zero]
  have hΦ0 : Φ = 0 := hfg Φ hΦ_eval
  have hP'0 : P' = 0 := by
    have := congrArg (MvPolynomial.sumAlgEquiv ℚ α β) hΦ0
    simpa [Φ] using this
  ext m
  by_cases hm : m ∈ P.support
  · have hm0 : P'.coeff m = 0 := by rw [hP'0]; simp
    have hcoeffP' : P'.coeff m = Q_fn m := by
      simp only [P', coeff_sum]
      rw [Finset.sum_eq_single m]
      · simp [coeff_monomial]
      · intro m' _ hm'; simp [coeff_monomial, hm']
      · intro h; exact absurd hm h
    rw [hcoeffP'] at hm0
    have hev : (D : L) * (P.coeff m : L) = 0 := by
      rw [← hQ_eval m, hm0, map_zero]
    have hcoeff0 : (P.coeff m : L) = 0 := (mul_eq_zero.mp hev).resolve_left hD_ne
    simpa using Subtype.ext (show (P.coeff m : L) = ((0 : E) : L) by simpa using hcoeff0)
  · simpa [MvPolynomial.mem_support_iff] using hm

/-- **Shimizu's Lemma 4.2 (`lem:log-independence`, `arXiv:2612.29355v1`)**:
Let `F` be a number field, `ι : F →+* ℂ_[p]` a ring embedding, and let `a_1, ..., a_m` and
`b_1, ..., b_n` be elements of `F` of unit `p`-adic norm under `ι`.
Suppose each `a_i` has a finite place `w_i` of `F` where `v_{w_i}(a_i) ≠ 1`,
`v_{w_i}(a_j) = 1` for `j ≠ i`, and `v_{w_i}(b_k) = 1` for all `k`.
Then `log_p(ι(a_1)), ..., log_p(ι(a_m))` are algebraically independent over
`E = ℚ(log_p(ι(b_1)), ..., log_p(ι(b_n)))`. -/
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
  classical
  have ha_ne : ∀ i, a i ≠ 0 := fun i hi => by
    have := ha_unit i; simp [hi] at this
  have hb_ne : ∀ k, b k ≠ 0 := fun k hk => by
    have := hb_unit k; simp [hk] at this
  have hrat_alg : ∀ x : F, IsAlgebraic ℚ (ι x) := fun x => by
    have hx : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
    obtain ⟨P, hP_ne, hP_ev⟩ := hx
    refine ⟨P, hP_ne, ?_⟩
    have hcomp : ι.comp (algebraMap ℚ F) = algebraMap ℚ ℂ_[p] := Subsingleton.elim _ _
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hP_ev,
      map_zero]
  -- Step 1: No nontrivial `ℚ`-linear combination of `log(ι(a_i))` lies in `span ℚ (log(ι(b_k)))`.
  have hno_rel : ∀ (s : Fin m → ℚ) (t : Fin n → ℚ),
      ∑ i : Fin m, (s i : ℂ_[p]) * log (ι (a i)) +
      ∑ k : Fin n, (t k : ℂ_[p]) * log (ι (b k)) = 0 →
      ∀ i : Fin m, s i = 0 := by
    intro s t hst
    let D : ℕ := (∏ i : Fin m, (s i).den) * (∏ k : Fin n, (t k).den)
    have hD_pos : 0 < D := Nat.mul_pos
      (Finset.prod_pos fun i _ => (s i).pos)
      (Finset.prod_pos fun k _ => (t k).pos)
    have hDs : ∀ i, ∃ s' : ℤ, (s' : ℚ) = (D : ℚ) * s i := fun i => by
      have hdvd : (s i).den ∣ D :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(s i).num * (q : ℤ), ?_⟩
      push_cast
      rw [hq, Nat.cast_mul, mul_comm ((s i).den : ℚ), mul_assoc, mul_comm ((s i).den : ℚ),
        Rat.mul_den_eq_num]
      ring
    have hDt : ∀ k, ∃ t' : ℤ, (t' : ℚ) = (D : ℚ) * t k := fun k => by
      have hdvd : (t k).den ∣ D :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(t k).num * (q : ℤ), ?_⟩
      push_cast
      rw [hq, Nat.cast_mul, mul_comm ((t k).den : ℚ), mul_assoc, mul_comm ((t k).den : ℚ),
        Rat.mul_den_eq_num]
      ring
    choose s' hs' using hDs
    choose t' ht' using hDt
    let c : Fin m ⊕ Fin n → ℂ_[p] := Sum.elim (ι ∘ a) (ι ∘ b)
    let r : Fin m ⊕ Fin n → ℤ := Sum.elim s' t'
    have hsum_int : ∑ u : Fin m ⊕ Fin n, (r u : ℂ_[p]) * log (c u) = 0 := by
      rw [Fintype.sum_sum_type]
      have hcast : ∀ (k : ℤ) (q : ℚ), (k : ℚ) = (D : ℚ) * q →
          (k : ℂ_[p]) = (D : ℂ_[p]) * (q : ℂ_[p]) := fun k q h => by
        have := congrArg (algebraMap ℚ ℂ_[p]) h
        simpa using this
      simp only [c, r, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      calc
        ∑ i, (s' i : ℂ_[p]) * log (ι (a i)) + ∑ k, (t' k : ℂ_[p]) * log (ι (b k))
            = ∑ i, ((D : ℂ_[p]) * (s i : ℂ_[p])) * log (ι (a i)) +
              ∑ k, ((D : ℂ_[p]) * (t k : ℂ_[p])) * log (ι (b k)) := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by rw [hcast _ _ (hs' i)]
              · refine Finset.sum_congr rfl fun k _ => by rw [hcast _ _ (ht' k)]
        _ = (D : ℂ_[p]) * (∑ i, (s i : ℂ_[p]) * log (ι (a i)) +
              ∑ k, (t k : ℂ_[p]) * log (ι (b k))) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hst, mul_zero]
    have hc_norm : ∀ u, ‖c u‖ = 1 := by
      rintro (i | k)
      · exact ha_unit i
      · exact hb_unit k
    have hc_alg : ∀ u, IsAlgebraic ℚ (c u) := by
      rintro (i | k)
      · exact hrat_alg (a i)
      · exact hrat_alg (b k)
    obtain ⟨M, hM_pos, hM_eq⟩ :=
      log_linear_relation_of_norm_one_torsion hRel p c hc_norm hc_alg r hsum_int
    have hprod_F : ((∏ i : Fin m, a i ^ s' i) * (∏ k : Fin n, b k ^ t' k)) ^ M = 1 := by
      apply ι.injective
      rw [map_one, map_pow, map_mul, map_prod, map_prod]
      have h1 : (∏ u : Fin m ⊕ Fin n, c u ^ r u) =
          (∏ i : Fin m, ι (a i ^ s' i)) * (∏ k : Fin n, ι (b k ^ t' k)) := by
        rw [Fintype.prod_sum_type]
        congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by simp [c, r]
      rwa [← h1]
    intro i
    obtain ⟨w, hwi_ne, hwa_one, hwb_one⟩ := hsep i
    have hval := congrArg (w.valuation F) hprod_F
    rw [map_one, map_pow, map_mul, map_prod, map_prod] at hval
    have hprod_b : ∏ k : Fin n, w.valuation F (b k ^ t' k) = 1 :=
      Finset.prod_eq_one fun k _ => by rw [map_zpow₀, hwb_one k, one_zpow]
    have hprod_a : ∏ j : Fin m, w.valuation F (a j ^ s' j) =
        (w.valuation F (a i)) ^ s' i := by
      rw [Finset.prod_eq_single i]
      · rw [map_zpow₀]
      · intro j _ hji
        rw [map_zpow₀, hwa_one j hji, one_zpow]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod_a, hprod_b, mul_one, ← zpow_natCast, ← zpow_mul] at hval
    have hval_ne0 : w.valuation F (a i) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact ha_ne i
    have hexp0 : s' i * (M : ℤ) = 0 := by
      obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hval_ne0
      rw [← hg] at hval hwi_ne
      have hg_ne1 : g ≠ 1 := fun h => hwi_ne (by simp [h])
      have hgz : g ^ (s' i * (M : ℤ)) = 1 := by
        have hcoe : ((g ^ (s' i * (M : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
            (1 : WithZero (Multiplicative ℤ)) := by
          simpa using hval
        exact WithZero.coe_injective hcoe
      have hadd : (s' i * (M : ℤ)) * Multiplicative.toAdd g = 0 := by
        have := congrArg Multiplicative.toAdd hgz
        simpa [toAdd_zpow, zsmul_eq_mul] using this
      have hg_add_ne : Multiplicative.toAdd g ≠ 0 := fun h =>
        hg_ne1 (by simpa using congrArg Multiplicative.ofAdd h)
      exact (mul_eq_zero.mp hadd).resolve_right hg_add_ne
    have hs'0 : s' i = 0 := (mul_eq_zero.mp hexp0).resolve_right (Int.natCast_ne_zero.mpr hM_pos.ne')
    have hDs0 : (D : ℚ) * s i = 0 := by rw [← hs' i, hs'0]; simp
    exact (mul_eq_zero.mp hDs0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  -- Step 2: Pick a maximal `ℚ`-linearly independent subset `S` of `{log(ι(b_k))}`.
  obtain ⟨S, hS_sub, hS_span, hS_lin⟩ :=
    exists_linearIndependent ℚ (Set.range (log ∘ ι ∘ b))
  have hS_fin : S.Finite := (Set.finite_range _).subset hS_sub
  let : Fintype S := hS_fin.fintype
  have hS_pre : ∀ x : S, ∃ k : Fin n, log (ι (b k)) = x.1 := fun x => hS_sub x.2
  choose idx hidx using hS_pre
  let bS : S → ℂ_[p] := fun x => ι (b (idx x))
  have hlog_bS : log ∘ bS = ((↑) : S → ℂ_[p]) := by
    ext x; exact hidx x
  -- Step 3: `Sum.elim (log ∘ ι ∘ a) (log ∘ bS)` is `ℚ`-linearly independent.
  have hlin_comb : LinearIndependent ℚ (log ∘ Sum.elim (ι ∘ a) bS) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hsum' : ∑ i : Fin m, (coeff (Sum.inl i) : ℂ_[p]) * log (ι (a i)) +
        ∑ x : S, (coeff (Sum.inr x) : ℂ_[p]) * log (ι (b (idx x))) = 0 := by
      rw [Fintype.sum_sum_type] at hsum
      simpa [Rat.smul_def, bS] using hsum
    let t : Fin n → ℚ := fun k => ∑ x ∈ Finset.univ.filter (fun x : S => idx x = k),
      coeff (Sum.inr x)
    have hsum_t : ∑ x : S, (coeff (Sum.inr x) : ℂ_[p]) * log (ι (b (idx x))) =
        ∑ k : Fin n, (t k : ℂ_[p]) * log (ι (b k)) := by
      calc
        ∑ x : S, (coeff (Sum.inr x) : ℂ_[p]) * log (ι (b (idx x)))
            = ∑ k : Fin n, ∑ x ∈ Finset.univ.filter (fun x : S => idx x = k),
                (coeff (Sum.inr x) : ℂ_[p]) * log (ι (b (idx x))) := by
              rw [Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (idx x))]
        _ = ∑ k : Fin n, (t k : ℂ_[p]) * log (ι (b k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [t, Rat.cast_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [(Finset.mem_filter.mp hx).2]
    have hs0 : ∀ i : Fin m, coeff (Sum.inl i) = 0 :=
      hno_rel (fun i => coeff (Sum.inl i)) t (by rwa [← hsum_t])
    have hS0 : ∀ x : S, coeff (Sum.inr x) = 0 := by
      have hlin' := Fintype.linearIndependent_iff.mp hS_lin
      refine hlin' (fun x => coeff (Sum.inr x)) ?_
      have h1 := hsum'
      simp only [hs0, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hidx x]
      exact Rat.smul_def (coeff (Sum.inr x)) (log (ι (b (idx x))))
    rintro (i | x)
    · exact hs0 i
    · exact hS0 x
  -- Step 4: Apply `PadicLogarithmsStatement` to get algebraic independence over `ℚ`.
  have halg_comb : AlgebraicIndependent ℚ (Sum.elim (log ∘ ι ∘ a) (log ∘ bS)) := by
    have h1 := hLog p (Fin m ⊕ S) (Sum.elim (ι ∘ a) bS)
      (by rintro (i | x)
          · exact fun h => ha_ne i (ι.injective (by simpa using h))
          · exact fun h => hb_ne (idx x) (ι.injective (by simpa [bS] using h)))
      (by rintro (i | x)
          · exact hrat_alg (a i)
          · exact hrat_alg (b (idx x)))
      hlin_comb
    have hcomp : log ∘ Sum.elim (ι ∘ a) bS = Sum.elim (log ∘ ι ∘ a) (log ∘ bS) := by
      ext (i | x) <;> rfl
    rw [hcomp] at h1
    exact algebraicIndependent_rat_of_cpAlg h1
  -- Step 5: `adjoin ℚ (range (log ∘ ι ∘ b)) = adjoin ℚ (range (log ∘ bS))`.
  have hE_eq : IntermediateField.adjoin ℚ (Set.range (log ∘ ι ∘ b)) =
      IntermediateField.adjoin ℚ (Set.range (log ∘ bS)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨k, rfl⟩
      have hy_span : log (ι (b k)) ∈ Submodule.span ℚ S := by
        rw [hS_span]
        exact Submodule.subset_span ⟨k, rfl⟩
      have hspan_le : Submodule.span ℚ S ≤
          (IntermediateField.adjoin ℚ (Set.range (log ∘ bS))).toSubmodule := by
        rw [Submodule.span_le]
        intro z hz
        rw [hlog_bS]
        exact IntermediateField.subset_adjoin ℚ _ (by simpa using hz)
      exact hspan_le hy_span
    · apply IntermediateField.adjoin.mono
      rw [hlog_bS]
      simpa using hS_sub
  rw [hE_eq]
  exact algebraicIndependent_over_adjoin halg_comb

/-- Helper for Lemma 4.3: if `q ∈ I` and `I ≤ (q) ⊔ I^2` in a commutative ring, then
`I^n ≤ (q^n) ⊔ I^(n+1)` for every `n : ℕ`. -/
private lemma ideal_pow_le_span_pow_sup {R : Type*} [CommRing R] {q : R} {I : Ideal R}
    (hq : q ∈ I) (he : I ≤ Ideal.span {q} ⊔ I ^ 2) :
    ∀ n : ℕ, I ^ n ≤ Ideal.span {q ^ n} ⊔ I ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := ideal_pow_le_span_pow_sup hq he n
    calc
      I ^ (n + 1) = I ^ n * I := pow_succ I n
      _ ≤ (Ideal.span {q ^ n} ⊔ I ^ (n + 1)) * (Ideal.span {q} ⊔ I ^ 2) :=
            Ideal.mul_mono ih he
      _ = (Ideal.span {q ^ n} * Ideal.span {q} ⊔ Ideal.span {q ^ n} * I ^ 2) ⊔
          (I ^ (n + 1) * Ideal.span {q} ⊔ I ^ (n + 1) * I ^ 2) := by
            rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      _ ≤ Ideal.span {q ^ (n + 1)} ⊔ I ^ (n + 2) := by
            have h1 : Ideal.span {q ^ n} * Ideal.span {q} ≤ Ideal.span {q ^ (n + 1)} := by
              rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ]
            have hqn : Ideal.span {q ^ n} ≤ I ^ n := by
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.pow_mem_pow hq n
            have hq1 : Ideal.span {q} ≤ I := by
              rw [Ideal.span_singleton_le_iff_mem]; exact hq
            have h2 : Ideal.span {q ^ n} * I ^ 2 ≤ I ^ (n + 2) := by
              calc Ideal.span {q ^ n} * I ^ 2 ≤ I ^ n * I ^ 2 := Ideal.mul_mono_left hqn
                _ = I ^ (n + 2) := (pow_add I n 2).symm
            have h3 : I ^ (n + 1) * Ideal.span {q} ≤ I ^ (n + 2) := by
              calc I ^ (n + 1) * Ideal.span {q} ≤ I ^ (n + 1) * I := Ideal.mul_mono_right hq1
                _ = I ^ (n + 2) := (pow_succ I (n + 1)).symm
            have h4 : I ^ (n + 1) * I ^ 2 ≤ I ^ (n + 2) := by
              rw [← pow_add]
              exact Ideal.pow_le_pow_right (by omega)
            exact sup_le
              (sup_le (le_sup_of_le_left h1) (le_sup_of_le_right h2))
              (sup_le (le_sup_of_le_right h3) (le_sup_of_le_right h4))

/-- Helper for Lemma 4.3: for a degree-1 unramified ideal `I` over `q` (`f = 1, e = 1`),
every element of `R` is congruent to an integer modulo `I^n` for every `n : ℕ`. -/
private lemma exists_int_sub_mem_pow {R : Type*} [CommRing R] {q : ℕ} {I : Ideal R}
    (hq : (q : R) ∈ I)
    (hf : ∀ x : R, ∃ c : ℤ, x - (c : R) ∈ I)
    (he : I ≤ Ideal.span {(q : R)} ⊔ I ^ 2) :
    ∀ (n : ℕ) (x : R), ∃ c : ℤ, x - (c : R) ∈ I ^ n
  | 0, _ => ⟨0, by simp⟩
  | n + 1, x => by
    obtain ⟨c, hc⟩ := exists_int_sub_mem_pow hq hf he n x
    have hsplit := ideal_pow_le_span_pow_sup hq he n hc
    rw [Submodule.mem_sup] at hsplit
    obtain ⟨u, hu, y, hy, hxy⟩ := hsplit
    rw [Ideal.mem_span_singleton'] at hu
    obtain ⟨r, rfl⟩ := hu
    obtain ⟨d, hd⟩ := hf r
    refine ⟨c + d * (q : ℤ) ^ n, ?_⟩
    have heq : x - ((c + d * (q : ℤ) ^ n : ℤ) : R) = (r - (d : R)) * (q : R) ^ n + y := by
      push_cast
      have : x - (c : R) = r * (q : R) ^ n + y := hxy.symm
      linear_combination this
    rw [heq]
    have h1 : (r - (d : R)) * (q : R) ^ n ∈ I ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hd (Ideal.pow_mem_pow hq n)
    exact (I ^ (n + 1)).add_mem h1 hy

/-- In a Dedekind domain, a prime `v` with `q ∈ v` and `q ∉ v^2` (ramification index `e = 1`)
satisfies `v ≤ (q) ⊔ v^2`. -/
lemma ramification_one_le_span_sup_sq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {q : ℕ} (v : HeightOneSpectrum R)
    (hq_mem : (q : R) ∈ v.asIdeal) (hq_not_sq : (q : R) ∉ v.asIdeal ^ 2) :
    v.asIdeal ≤ Ideal.span {(q : R)} ⊔ v.asIdeal ^ 2 := by
  let J := Ideal.span {(q : R)} ⊔ v.asIdeal ^ 2
  have hJ_le_v : J ≤ v.asIdeal :=
    sup_le (by rw [Ideal.span_singleton_le_iff_mem]; exact hq_mem) (Ideal.pow_le_self (by decide))
  have hJ_dvd_v2 : J ∣ v.asIdeal ^ 2 := Ideal.dvd_iff_le.mpr le_sup_right
  have hv_prime : Prime v.asIdeal := v.prime
  have hcases := (dvd_prime_pow hv_prime 2).mp hJ_dvd_v2
  obtain ⟨k, hk_le, hk_assoc⟩ := hcases
  have hJ_eq : J = v.asIdeal ^ k := associated_iff_eq.mp hk_assoc
  interval_cases k
  · have : (⊤ : Ideal R) ≤ v.asIdeal := by simpa [hJ_eq] using hJ_le_v
    exact absurd (top_unique this) v.isPrime.ne_top
  · rw [pow_one] at hJ_eq
    exact hJ_eq.symm.le
  · have hqJ : (q : R) ∈ J :=
      Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    rw [hJ_eq] at hqJ
    exact absurd hqJ hq_not_sq

/-- Restricting a `ℚ`-algebra embedding `τ : K →ₐ[ℚ] F` between number fields to rings of integers. -/
private def restrictRingOfIntegers {K F : Type*} [Field K] [Field F]
    [NumberField K] [NumberField F] (τ : K →ₐ[ℚ] F) : 𝓞 K →+* 𝓞 F where
  toFun x := ⟨τ (x : K), IsIntegral.map (τ.restrictScalars ℤ) x.2⟩
  map_one' := Subtype.ext (map_one τ)
  map_mul' x y := Subtype.ext (map_mul τ (x : K) (y : K))
  map_zero' := Subtype.ext (map_zero τ)
  map_add' x y := Subtype.ext (map_add τ (x : K) (y : K))

/-- **Shimizu's Lemma 4.3 (`lem:degree-one-supports`, `arXiv:2612.29355v1`)**:
Let `K, F` be number fields, `q` a rational prime, `v` a degree-1 prime of `K` above `q`
(`e(v/q) = 1` and `f(v/q) = 1`), and `a ∈ 𝓞 K`, `s > 0` with `(a) = v^s`.
Then for `ℚ`-algebra embeddings `τ, τ₁, τ₂ : K →ₐ[ℚ] F`:
1. Every finite place `w` of `F` in the support of `τ(a)` lies over `q`.
2. The support of `τ(a)` in `F` is nonempty.
3. If `w` lies in the support of both `τ₁(a)` and `τ₂(a)`, then `τ₁ = τ₂`. -/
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
  have he : v.asIdeal ≤ Ideal.span {(q : 𝓞 K)} ⊔ v.asIdeal ^ 2 :=
    ramification_one_le_span_sup_sq v hq_mem hq_not_sq
  have ha_ne0 : a ≠ 0 := by
    intro h0
    have hbot : v.asIdeal ^ s = ⊥ := by simpa [h0] using ha_ideal.symm
    exact pow_ne_zero s v.ne_bot hbot
  have hmem_of_val_ne1 : ∀ (τ : K →ₐ[ℚ] F) (w : HeightOneSpectrum (𝓞 F)),
      w.valuation F (τ (a : K)) ≠ 1 → restrictRingOfIntegers τ a ∈ w.asIdeal := by
    intro τ w hne
    have hval_eq : w.valuation F (τ (a : K)) = w.intValuation (restrictRingOfIntegers τ a) := by
      change w.valuation F (algebraMap (𝓞 F) F (restrictRingOfIntegers τ a)) = _
      exact HeightOneSpectrum.valuation_of_algebraMap w (restrictRingOfIntegers τ a)
    rw [hval_eq] at hne
    have hle : w.intValuation (restrictRingOfIntegers τ a) ≤ 1 :=
      w.intValuation_le_one _
    have hlt : w.intValuation (restrictRingOfIntegers τ a) < 1 := lt_of_le_of_ne hle hne
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).mp hlt
  have hcomap_eq : ∀ (τ : K →ₐ[ℚ] F) (w : HeightOneSpectrum (𝓞 F)),
      restrictRingOfIntegers τ a ∈ w.asIdeal →
      Ideal.comap (restrictRingOfIntegers τ) w.asIdeal = v.asIdeal := by
    intro τ w hmem
    have hspan_le : Ideal.span {a} ≤ Ideal.comap (restrictRingOfIntegers τ) w.asIdeal := by
      rw [Ideal.span_singleton_le_iff_mem]; exact hmem
    rw [ha_ideal] at hspan_le
    have hprime_comap : (Ideal.comap (restrictRingOfIntegers τ) w.asIdeal).IsPrime :=
      Ideal.IsPrime.comap (restrictRingOfIntegers τ) (hK := w.isPrime)
    have hv_le : v.asIdeal ≤ Ideal.comap (restrictRingOfIntegers τ) w.asIdeal :=
      hprime_comap.le_of_pow_le hspan_le
    have hne_top : Ideal.comap (restrictRingOfIntegers τ) w.asIdeal ≠ ⊤ := hprime_comap.ne_top
    exact (v.isMaximal.eq_of_le hne_top hv_le).symm
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Every prime `w` in the support of `τ(a)` lies above `q`.
    intro τ w hne
    have hmem := hmem_of_val_ne1 τ w hne
    have hcom := hcomap_eq τ w hmem
    have hq_com : (q : 𝓞 K) ∈ Ideal.comap (restrictRingOfIntegers τ) w.asIdeal := by
      rwa [hcom]
    simpa [Ideal.mem_comap] using hq_com
  · -- Part 2: The support of `τ(a)` is nonempty.
    intro τ
    have hnot_unit : ¬ IsUnit (restrictRingOfIntegers τ a) := by
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      have huK : IsIntegral ℤ ((a : K)⁻¹) := by
        have hτ_inv : τ ((a : K)⁻¹) = ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
          have haK_ne : (a : K) ≠ 0 := fun h => ha_ne0 (Subtype.ext h)
          have h1 : τ (a : K) * (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
            have h2 : (restrictRingOfIntegers τ a : 𝓞 F) * ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
              rw [← hu_eq]; exact Units.mul_inv u
            have h3 : (algebraMap (𝓞 F) F (restrictRingOfIntegers τ a)) *
                (algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
              simpa [map_mul, map_one] using congrArg (algebraMap (𝓞 F) F) h2
            exact h3
          exact mul_left_cancel₀ (map_ne_zero_iff τ τ.injective |>.mpr haK_ne)
            (by rw [← map_mul, mul_inv_cancel₀ haK_ne, map_one, h1])
        have hintF : IsIntegral ℤ (τ ((a : K)⁻¹)) := by
          rw [hτ_inv]
          exact ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F).2
        obtain ⟨P, hP_monic, hP_eval⟩ := hintF
        refine ⟨P, hP_monic, ?_⟩
        apply τ.injective
        have hhom : (τ.toRingHom).comp (algebraMap ℤ K) = algebraMap ℤ F := Subsingleton.elim _ _
        change τ.toRingHom (Polynomial.eval₂ (algebraMap ℤ K) (a : K)⁻¹ P) = τ.toRingHom 0
        rw [Polynomial.hom_eval₂, hhom, map_zero]
        exact hP_eval
      have ha_unit : IsUnit a := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, huK⟩, ?_⟩
        apply Subtype.ext
        have haK_ne : (a : K) ≠ 0 := fun h => ha_ne0 (Subtype.ext h)
        exact mul_inv_cancel₀ haK_ne
      have hspan_top : Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.mpr ha_unit
      rw [ha_ideal] at hspan_top
      have hv_top : v.asIdeal = ⊤ := by
        have : (⊤ : Ideal (𝓞 K)) ≤ v.asIdeal := by
          rw [← hspan_top]
          exact Ideal.pow_le_self hs.ne'
        exact top_unique this
      exact v.isPrime.ne_top hv_top
    have hspan_ne_top : Ideal.span {restrictRingOfIntegers τ a} ≠ ⊤ := by
      rwa [ne_eq, Ideal.span_singleton_eq_top]
    obtain ⟨m, hm_max, hle_m⟩ := Ideal.exists_le_maximal _ hspan_ne_top
    have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have h0 : restrictRingOfIntegers τ a = 0 := by
        have : restrictRingOfIntegers τ a ∈ (⊥ : Ideal (𝓞 F)) :=
          hbot ▸ hle_m (Ideal.subset_span (Set.mem_singleton _))
        simpa using this
      have ha0 : (a : K) = 0 := by
        have hval : τ (a : K) = 0 := congrArg Subtype.val h0
        exact τ.injective (hval.trans (map_zero τ).symm)
      exact ha_ne0 (Subtype.ext ha0)
    let w : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, hm_ne_bot⟩
    refine ⟨w, ?_⟩
    have hmem : restrictRingOfIntegers τ a ∈ w.asIdeal :=
      hle_m (Ideal.subset_span (Set.mem_singleton _))
    have hlt : w.intValuation (restrictRingOfIntegers τ a) < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).mpr hmem
    have hval_eq : w.valuation F (τ (a : K)) = w.intValuation (restrictRingOfIntegers τ a) := by
      change w.valuation F (algebraMap (𝓞 F) F (restrictRingOfIntegers τ a)) = _
      exact HeightOneSpectrum.valuation_of_algebraMap w (restrictRingOfIntegers τ a)
    rw [hval_eq]
    exact hlt.ne
  · -- Part 3: Pairwise disjoint supports (`τ₁ = τ₂` if they share a prime `w`).
    intro τ₁ τ₂ w h1 h2
    have hcom1 := hcomap_eq τ₁ w (hmem_of_val_ne1 τ₁ w h1)
    have hcom2 := hcomap_eq τ₂ w (hmem_of_val_ne1 τ₂ w h2)
    have hagree_O : ∀ x : 𝓞 K, restrictRingOfIntegers τ₁ x = restrictRingOfIntegers τ₂ x := by
      intro x
      have hmem_pow : ∀ n : ℕ,
          restrictRingOfIntegers τ₁ x - restrictRingOfIntegers τ₂ x ∈ w.asIdeal ^ n := by
        intro n
        obtain ⟨c, hc⟩ := exists_int_sub_mem_pow hq_mem hf he n x
        have hc1 : restrictRingOfIntegers τ₁ (x - (c : 𝓞 K)) ∈ w.asIdeal ^ n := by
          have hmap_le : Ideal.map (restrictRingOfIntegers τ₁) (v.asIdeal ^ n) ≤ w.asIdeal ^ n := by
            rw [Ideal.map_pow]
            apply Ideal.pow_right_mono
            rw [Ideal.map_le_iff_le_comap, hcom1]
          exact hmap_le (Ideal.mem_map_of_mem _ hc)
        have hc2 : restrictRingOfIntegers τ₂ (x - (c : 𝓞 K)) ∈ w.asIdeal ^ n := by
          have hmap_le : Ideal.map (restrictRingOfIntegers τ₂) (v.asIdeal ^ n) ≤ w.asIdeal ^ n := by
            rw [Ideal.map_pow]
            apply Ideal.pow_right_mono
            rw [Ideal.map_le_iff_le_comap, hcom2]
          exact hmap_le (Ideal.mem_map_of_mem _ hc)
        have hdiff : restrictRingOfIntegers τ₁ x - restrictRingOfIntegers τ₂ x =
            restrictRingOfIntegers τ₁ (x - (c : 𝓞 K)) -
            restrictRingOfIntegers τ₂ (x - (c : 𝓞 K)) := by
          simp [map_sub, map_intCast]
        rw [hdiff]
        exact (w.asIdeal ^ n).sub_mem hc1 hc2
      let z := restrictRingOfIntegers τ₁ x - restrictRingOfIntegers τ₂ x
      have hz0 : z = 0 := by
        by_contra hne
        have hval_ne : w.intValuation z ≠ 0 := by
          have hval_eq : w.valuation F (algebraMap (𝓞 F) F z) = w.intValuation z :=
            HeightOneSpectrum.valuation_of_algebraMap w z
          rw [← hval_eq, ne_eq, Valuation.zero_iff]
          intro hzF
          exact hne (Subtype.ext hzF)
        obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hval_ne
        let k : ℤ := Multiplicative.toAdd g
        let N : ℕ := (-k).toNat + 1
        have hN : z ∈ w.asIdeal ^ N := hmem_pow N
        have hle : w.intValuation z ≤ Multiplicative.ofAdd (-(N : ℤ)) :=
          (HeightOneSpectrum.intValuation_le_pow_iff_mem w z N).mpr hN
        rw [← hg] at hle
        have hle' : g ≤ Multiplicative.ofAdd (-(N : ℤ)) := WithZero.coe_le_coe.mp hle
        have hadd : k ≤ -(N : ℤ) := by
          exact (Multiplicative.toAdd_le.mpr hle')
        omega
      exact sub_eq_zero.mp hz0
    ext y
    obtain ⟨⟨num, den⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) y
    have hnum : τ₁ (num : K) = τ₂ (num : K) := congrArg Subtype.val (hagree_O num)
    have hden' : τ₁ (den.1 : K) = τ₂ (den.1 : K) := congrArg Subtype.val (hagree_O den.1)
    have hden_ne : (den.1 : K) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero den.2 (Subtype.ext h0)
    have h1 := congrArg τ₁ hy
    have h2 := congrArg τ₂ hy
    simp only [map_mul] at h1 h2
    have hτ1_den_ne : τ₁ (den.1 : K) ≠ 0 := (map_ne_zero_iff τ₁ τ₁.injective).mpr hden_ne
    have heq_mul : τ₁ y * τ₁ (den.1 : K) = τ₂ y * τ₁ (den.1 : K) := by
      calc τ₁ y * τ₁ (den.1 : K) = τ₁ (num : K) := h1
        _ = τ₂ (num : K) := hnum
        _ = τ₂ y * τ₂ (den.1 : K) := h2.symm
        _ = τ₂ y * τ₁ (den.1 : K) := by rw [← hden']
    exact mul_right_cancel₀ hτ1_den_ne heq_mul

end ProPAnabelian
end
