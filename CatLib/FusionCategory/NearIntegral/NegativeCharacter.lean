/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:23:03 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.InducedMultiplicity
public import CatLib.FusionCategory.Center.WeakTransfer
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv

/-! # The negative character and the corresponding summand of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "D" => fusionFPDim ℂ ρ.rep
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "B" => fusionBasedRingData (C:=C) ℂ
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
include h


def negativeCharacter : GrothendieckRing C →+* ℂ :=
  (h.basedRing.negativeCharacter (fusionBasedRingData_isFusion ℂ).2).comp
    (grothendieckFusionEquiv ℂ).toRingHom

theorem negative_ordinary {i : I} (hi : i ≠ ρ) :
    h.negativeCharacter (of i.rep) = (fusionFPDim ℂ i.rep : ℂ) := by
  simp only [negativeCharacter,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,grothendieckFusionEquiv_of,fusionObjectClass_rep,
    fusionFPDim_eq_basedRing]
  exact h.basedRing.negativeCharacter_basis (fusionBasedRingData_isFusion ℂ).2 hi

theorem negative_exceptional :
    h.negativeCharacter (of ρ.rep) = (((κ:ℝ) - D : ℝ) : ℂ) := by
  have q := h.basedRing.negativeCharacter_exceptional (fusionBasedRingData_isFusion ℂ).2
  simp only [negativeCharacter,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,grothendieckFusionEquiv_of,fusionObjectClass_rep,
    fusionFPDim_eq_basedRing]
  simpa only [BasedRingData.nearKappa,PositiveBasis.coeff,
    show (B).basis = fusionClassBasis (C:=C) ℂ from rfl,fusionClassBasis_mul_coeff,
    Int.cast_natCast] using q

theorem negative_codegree :
    dualCodegree h.negativeCharacter = (N : ℂ) + (((κ:ℝ) - D : ℝ) : ℂ)^2 := by
  rw [dualCodegree_eq_sum_normSq,← sum_erase_add _ _ (mem_univ ρ),h.negative_exceptional,
    Complex.ofReal_add,Complex.normSq_ofReal,Complex.ofReal_mul,← sq,← Complex.ofReal_intCast,← h.mass]
  congr 1
  apply congrArg Complex.ofReal
  refine sum_congr rfl fun i hi => ?_
  rw [h.negative_ordinary (mem_erase.mp hi).1,Complex.normSq_ofReal,sq]

theorem weak_kappa_lt (weak : IsWeaklyIntegralFusion (C:=C) ℂ) :
    (κ:ℤ) < N := by
  by_cases zero : κ = 0
  · rw [zero,Nat.cast_zero]; exact h.mass_positive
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
  have val : D = (z:ℝ) := by exact_mod_cast hz.symm
  have e := h.fp_square
  have pos := fusionFPDim_rep_pos ℂ ρ
  rw [val] at e pos
  have zi : 0 < z := by exact_mod_cast pos
  have eq : z^2 = N + κ*z := by exact_mod_cast e
  have le : (κ:ℤ) < z := by
    have np := h.mass_positive
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show (κ:ℤ)+1 ≤ z by omega) zi.le]

/-- Formula (19) as a ratio of formal codegrees, without a choice of pivot. -/
theorem negative_ratio :
    (N:ℂ) * ((F:ℂ) / dualCodegree h.negativeCharacter) = (D:ℂ)^2 := by
  rw [h.negative_codegree,h.global_real]
  suffices (N:ℝ) * (((N:ℝ)+D^2)/((N:ℝ)+((κ:ℝ)-D)^2)) = D^2 by exact_mod_cast this
  have np : (0:ℝ) < N := by exact_mod_cast h.mass_positive
  have nz : (N:ℝ)+((κ:ℝ)-D)^2 ≠ 0 := by positivity
  rw [← mul_div_assoc,div_eq_iff nz]
  linear_combination (D*((κ:ℝ)-D)-(N:ℝ))*h.fp_square

theorem negative_dimension (hs : p.IsSpherical)
    (dim : ∀ i : I, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (b : L) (line : Line p b h.negativeCharacter) :
    (N:ℝ) * fusionFPDim ℂ b.rep.1 = D^2 := by
  have v := line.dimension hs
  have e : pivotalDimension ℂ p b.rep.1 = (fusionFPDim ℂ b.rep.1 : ℂ) := by
    rw [pivotalDimension_sum_simples,fusionFPDim_sum_simples]
    simp only [dim,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [e,h.pivotal_global,dim ρ,← h.global_eq] at v
  have q := h.negative_ratio
  rw [← v] at q
  exact_mod_cast q

theorem weak_negative_dimension (weak : IsWeaklyIntegralFusion (C:=C) ℂ)
    (hs : p.IsSpherical) (b : L) (line : Line p b h.negativeCharacter) :
    (N:ℝ) * fusionFPDim ℂ b.rep.1 = D^2 := by
  have q := h.negative_ratio
  rw [← (line.weak_dimension hs weak).2] at q
  exact_mod_cast q

omit h in
theorem vacuum_exceptional_bound (hu : fusionUnitClass ℂ ≠ ρ)
    (b : L) (one : vacuum b = 1) (nonzero : coeff b ρ ≠ 0) :
    1 + D ≤ fusionFPDim ℂ b.rep.1 := by
  let v := fusionUnitClass (C:=C) ℂ
  rw [fusionFPDim_sum_simples ℂ b.rep.1,← sum_erase_add _ _ (mem_univ ρ)]
  apply add_le_add
  · refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (fusionFPDim_rep_pos ℂ j).le) (mem_erase.mpr ⟨hu,mem_univ v⟩))
    change 1 ≤ (vacuum b:ℝ) * fusionFPDim ℂ v.rep
    rw [one,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Nat.cast_one,one_mul]
  exact le_mul_of_one_le_left (fusionFPDim_rep_pos ℂ ρ).le
    (show (1:ℝ) ≤ (coeff b ρ:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nonzero)

/-- Dong–Schopieray, Lemma 4.2, for the line of the negative character. -/
theorem negative_restriction (weak : IsWeaklyIntegralFusion (C:=C) ℂ)
    (hs : p.IsSpherical)
    (b : L) (line : Line p b h.negativeCharacter) : coeff b ρ = 0 := by
  by_contra nonzero
  have np : (0:ℝ) < N := by exact_mod_cast h.mass_positive
  have kp : (κ:ℝ) < N := by exact_mod_cast h.weak_kappa_lt weak
  have hu : fusionUnitClass ℂ ≠ ρ := by
    obtain ⟨S,mem⟩ := h
    exact (mem _).mp S.unit
  have t := mul_le_mul_of_nonneg_left (vacuum_exceptional_bound hu b line.one nonzero) np.le
  rw [h.weak_negative_dimension p weak hs b line,h.fp_square] at t
  linarith [mul_lt_mul_of_pos_right kp (fusionFPDim_rep_pos ℂ ρ)]

/-- No spherical structure or choice of central summand is required as input. -/
theorem weak_negative_summand (weak : IsWeaklyIntegralFusion (C:=C) ℂ) :
    ∃ p : PivotalStructure C, p.IsSpherical ∧
      (∀ i : I, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) ∧
      ∃! b : L, Line p b h.negativeCharacter ∧ coeff b ρ = 0 ∧
        (N:ℝ) * fusionFPDim ℂ b.rep.1 = D^2 := by
  obtain ⟨p,hs,pos⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak)
  have dim := p.dimension_eq_fpDim_of_positive pos
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨b,line⟩ := line_of_character p hs h.negativeCharacter
  exact ⟨p,hs,dim,b,⟨line,h.negative_restriction p weak hs b line,
    h.negative_dimension p hs dim b line⟩,fun _ q => q.1.constituent hs line⟩

theorem irrational_negative_restriction (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (hs : p.IsSpherical) (dim : pivotalDimension ℂ p ρ.rep = (D : ℂ))
    (b : L) (line : Line p b h.negativeCharacter) :
    of b.rep.1 = 1 + (coeff b ρ : ℤ) • of ρ.rep ∧ coeff b ρ ≠ 0 ∧
      N * (coeff b ρ : ℤ) = κ := by
  obtain ⟨σ,ne,sw⟩ := h.swap_roots p irr
  apply h.galois_restriction_mass p hs irr σ ne sw b (by rw [line.one]; decide)
  rw [line.dimension hs,h.negative_codegree,h.pivotal_global,map_add,map_intCast,map_pow,
    show σ (pivotalDimension ℂ p ρ.rep) = (κ:ℂ) - D from
      eq_sub_of_add_eq (by rw [← dim]; exact sw)]
  simp only [Complex.ofReal_sub,Complex.ofReal_natCast]

theorem negative_restriction_iff (hs : p.IsSpherical)
    (dim : pivotalDimension ℂ p ρ.rep = (D : ℂ))
    (b : L) (line : Line p b h.negativeCharacter) :
    coeff b ρ = 0 ↔ IsWeaklyIntegralFusion (C:=C) ℂ := by
  refine ⟨fun zero => ?_,fun weak => h.negative_restriction p weak hs b line⟩
  by_contra irr
  exact (h.irrational_negative_restriction p irr hs dim b line).2.1 zero

theorem weak_iff_kappa_lt :
    IsWeaklyIntegralFusion (C:=C) ℂ ↔ (κ:ℤ) < N := by
  refine ⟨h.weak_kappa_lt,fun small => ?_⟩
  by_cases zero : κ = 0
  · refine ⟨2*N,?_⟩
    rw [h.global_real,h.fp_square,zero,Nat.cast_zero,zero_mul,add_zero,
      Int.cast_mul,Int.cast_ofNat,two_mul]
  by_contra irr
  exact small.not_ge (Int.le_of_dvd (by exact_mod_cast Nat.pos_of_ne_zero zero)
    (h.mass_dvd_kappa irr))

/-- The multiplicity on the negative character line is the quotient in
Euclidean division of κ by N, in both the integral and irrational cases. -/
theorem negative_multiplicity (hs : p.IsSpherical)
    (dim : pivotalDimension ℂ p ρ.rep = (D : ℂ))
    (b : L) (line : Line p b h.negativeCharacter) :
    (coeff b ρ : ℤ) = (κ:ℤ) / N := by
  by_cases weak : IsWeaklyIntegralFusion (C:=C) ℂ
  · rw [h.negative_restriction p weak hs b line,Nat.cast_zero]
    exact (Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (h.weak_kappa_lt weak)).symm
  have e := (h.irrational_negative_restriction p weak hs dim b line).2.2
  rw [← e,Int.mul_ediv_cancel_left _ h.mass_positive.ne']

end CatLib.IsNearIntegralAt
