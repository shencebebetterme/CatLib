/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:06:02 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Balancing
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Weakly integral near-integral categories with central complement

Balancing computes the real part of the exceptional twist from the
global dimension. Its double is an integer of absolute value at most two.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
local notation "d" => (fun i : L => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : L => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (r : RibbonStructure C)
local notation "t" => twistScalar ℂ r
local notation "x" => ribbonSimpleDimensionOver ℂ r ρ
local notation "D" => fusionFPDim ℂ ρ.rep
local notation "F" => fusionGlobalFPDim (C := C) ℂ
include h


open scoped ComplexConjugate

theorem fp_square : D ^ 2 = (N : ℝ) + (κ : ℝ) * D := by
  rw [h.quadratic, h.mass, add_comm]

theorem global_real : F = (N : ℝ) + D ^ 2 := by
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
  change (∑ i : L, fusionFPDim ℂ i.rep ^ 2) = _
  rw [← sum_erase_add _ _ (mem_univ ρ), h.mass]

omit h in
theorem ribbon_square_of_weak (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    x ^ 2 = (D : ℂ) ^ 2 := by
  have norm : ‖x‖ = D := norm_pivotalDimension_eq_of_weaklyIntegral _ r.isSpherical weak ρ
  have real : conj x = x := ribbonSimpleDimension_real r ρ
  rw [← norm, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, real, sq]

theorem integral_of_central (central : ∀ i, i ≠ ρ → (Z).mem i)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) : IsIntegralFusion (C := C) ℂ := by
  have int : ∃ m : ℤ, D = m := by
    by_cases zero : κ = 0
    · obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
      let s := ribbonOfSphericalPivot ℂ p hs
      have mem := h.twist_sq_dimension_mem s zero (Int.castRingHom ℂ).range (fun j hj =>
        ⟨1, one_mem _, by rw [one_pow, (h.transparent_iff_twist s hj).mp (central j hj)]⟩)
      obtain ⟨m,e⟩ := mem
      change (m : ℂ) = _ at e
      have eq := congrArg norm e
      rw [norm_mul, norm_pow, ribbonTwist_norm_one, one_pow, one_mul, Complex.norm_intCast] at eq
      have norm : ‖ribbonSimpleDimensionOver ℂ s ρ‖ = D :=
        norm_pivotalDimension_eq_of_weaklyIntegral _ s.isSpherical weak ρ
      rw [norm] at eq
      exact ⟨|m|, by simpa using eq.symm⟩
    obtain ⟨m,hm⟩ := weak
    have fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (D : ℂ) = (D : ℂ) := by
      intro σ
      have q : (m : ℂ) = N + ((N : ℂ) + κ * (D : ℂ)) := by
        rw [h.global_real, h.fp_square] at hm
        exact_mod_cast hm.symm
      have move := congrArg σ q
      simp only [map_intCast, map_add, map_mul, map_natCast] at move
      exact mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr zero)
        (add_left_cancel (add_left_cancel (move.symm.trans q)))
    obtain ⟨z,hz⟩ := integer_of_fixed_complex
      ((isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (fusionFPDim_isIntegral ℂ _)) fixed
    change (z : ℂ) = (D : ℂ) at hz
    exact ⟨z, by exact_mod_cast hz.symm⟩
  have all (j : L) : ∃ m : ℤ, fusionFPDim ℂ j.rep = m := by
    by_cases e : j = ρ
    · exact e.symm ▸ int
    exact ⟨_, (h.fusion_natural e).trans (Int.cast_natCast _).symm⟩
  choose m hm using all
  intro X
  refine ⟨∑ i : L, (Module.finrank ℂ (i.rep ⟶ X) : ℤ) * m i, ?_⟩
  rw [fusionFPDim_sum_simples]
  simp only [hm, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

omit h in
theorem twist_trace_integral : IsIntegral ℤ (-(t ρ + (t ρ)⁻¹)) := by
  have tors := twistScalar_isOfFinOrder ℂ r ρ (Vafa.simpleTwist_isOfFinOrder ℂ r ρ)
  exact ((IsPrimitiveRoot.orderOf _ |>.isIntegral (orderOf_pos_iff.mpr tors)).add
    ((IsPrimitiveRoot.orderOf (t ρ)).inv.isIntegral (orderOf_pos_iff.mpr tors))).neg

theorem trace_integer_cases (central : ∀ i, i ≠ ρ → (Z).mem i)
    (ns : ¬ ∀ X Y : C, Centralizes X Y)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ 2 ∧ (a : ℂ) = -(t ρ + (t ρ)⁻¹) ∧
      (N : ℝ) * a = κ * D := by
  let w := -(t ρ + (t ρ)⁻¹)
  have eq : (N : ℂ) * w = (κ : ℂ) * (D : ℂ) := by
    have q : (D : ℂ) ^ 2 = N + (κ : ℂ) * (D : ℂ) := by exact_mod_cast h.fp_square
    rw [← ribbon_square_of_weak (ρ := ρ) r weak, h.ribbon_quadratic] at q
    dsimp only [w]
    rw [mul_neg, h.twist_relation r central ns, neg_mul, neg_neg]
    exact add_left_cancel q
  obtain ⟨m,hm⟩ := h.integral_of_central central weak ρ.rep
  rw [hm, Complex.ofReal_intCast] at eq
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ w = w := by
    have move := congrArg σ eq
    simp only [map_mul, map_natCast, map_intCast] at move
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr h.mass_positive.ne') (move.trans eq.symm)
  obtain ⟨a,ha⟩ := integer_of_fixed_complex (twist_trace_integral (ρ := ρ) r) fixed
  change (a : ℂ) = w at ha
  rw [← ha] at eq
  have e : (N : ℝ) * a = κ * D := by rw [hm]; exact_mod_cast eq
  refine ⟨a, ?_, ?_, ha, e⟩
  · have pos : (0 : ℝ) ≤ a := nonneg_of_mul_nonneg_right
      (e.symm ▸ mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ ρ).le)
      (by exact_mod_cast h.mass_positive : (0 : ℝ) < N)
    exact_mod_cast pos
  · have bound : ‖(a : ℂ)‖ ≤ 2 := by
      rw [ha]
      unfold w
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_inv, ribbonTwist_norm_one, inv_one]
      norm_num
    rw [Complex.norm_intCast] at bound
    have : (a : ℝ) ≤ 2 := (le_abs_self _).trans bound
    exact_mod_cast this

/-- The three numerical alternatives in Dong–Schopieray, Proposition 4.11. -/
theorem integral_alternatives (central : ∀ i, i ≠ ρ → (Z).mem i)
    (ns : ¬ ∀ X Y : C, Centralizes X Y)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    (t ρ ^ 2 = -1 ∧ κ = 0 ∧ F = 2 * (N : ℝ)) ∨
    (IsPrimitiveRoot (t ρ) 3 ∧ N = 2 * (κ : ℤ) ^ 2 ∧ F = 3 * (N : ℝ)) ∨
    (t ρ = -1 ∧ 4 * N = 3 * (κ : ℤ) ^ 2 ∧ F = 4 * (N : ℝ)) := by
  obtain ⟨a,lo,hi,tr,e⟩ := h.trace_integer_cases r central ns weak
  have nz : t ρ ≠ 0 := (Vafa.twistUnit ℂ r ρ).ne_zero
  have cycl : t ρ ^ 2 + (a : ℂ) * t ρ + 1 = 0 := by
    linear_combination t ρ * tr - mul_inv_cancel₀ nz
  have mass : 0 < (N : ℝ) := by exact_mod_cast h.mass_positive
  have d2 : D ^ 2 = (N : ℝ) * (a + 1 : ℝ) := by
    rw [h.fp_square, ← e]
    ring
  have total : F = (a + 2 : ℝ) * (N : ℝ) := by rw [h.global_real, d2]; ring
  have rel : (N : ℝ) * (a : ℝ) ^ 2 = (κ : ℝ) ^ 2 * (a + 1 : ℝ) := by
    apply mul_left_cancel₀ mass.ne'
    linear_combination ((N : ℝ) * a + κ * D) * e + (κ : ℝ) ^ 2 * d2
  interval_cases a <;> norm_num only [Int.cast_zero, Int.cast_one, Int.cast_ofNat,
    zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul] at cycl total rel e
  · refine .inl ⟨?_,?_,total⟩
    · linear_combination cycl
    · have pos := (fusionFPDim_rep_pos ℂ ρ).ne'
      simpa [pos] using e.symm
  · refine .inr (.inl ⟨?_,?_,total⟩)
    · have pow3 : t ρ ^ 3 = 1 := by linear_combination (t ρ - 1) * cycl
      have ord : orderOf (t ρ) = 3 := by
        refine ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one pow3)).resolve_left ?_
        intro one
        rw [orderOf_eq_one_iff.mp one] at cycl
        norm_num at cycl
      exact ord ▸ IsPrimitiveRoot.orderOf (t ρ)
    · have eq : (N : ℝ) = 2 * (κ : ℝ) ^ 2 := by linarith
      exact_mod_cast eq
  · refine .inr (.inr ⟨?_,?_,total⟩)
    · have sq : (t ρ + 1) ^ 2 = 0 := by linear_combination cycl
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp sq)
    · have eq : 4 * (N : ℝ) = 3 * (κ : ℝ) ^ 2 := by linarith
      exact_mod_cast eq

theorem tannakian_case (S : ClosedSimpleClasses ℂ C) (mem : ∀ i, S.mem i ↔ i ≠ ρ)
    (ns : ¬ ∀ X Y : C, Centralizes X Y) (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    letI := S.fusionCategory
    letI := inheritedSymmetry S (h.symmetric_complement S mem)
    IsTannakian ℂ S.Category →
      (Z) = S ∧ IsIntegralFusion (C := C) ℂ ∧
      ((t ρ ^ 2 = -1 ∧ κ = 0 ∧ F = 2 * (N : ℝ)) ∨
       (IsPrimitiveRoot (t ρ) 3 ∧ N = 2 * (κ : ℤ) ^ 2 ∧ F = 3 * (N : ℝ)) ∨
       (t ρ = -1 ∧ 4 * N = 3 * (κ : ℤ) ^ 2 ∧ F = 4 * (N : ℝ))) := by
  intro tan
  have le := (h.complement_tannakian_iff S mem).mp tan
  have central : ∀ i, i ≠ ρ → (Z).mem i := fun i hi => le ((mem i).mpr hi)
  refine ⟨le_antisymm ?_ le, h.integral_of_central central weak,
    h.integral_alternatives r central ns weak⟩
  intro i hi
  exact (mem i).mpr (fun e => ns (h.exceptional_transparent_iff.mp (e ▸ hi)))

end CatLib.IsNearIntegralAt
