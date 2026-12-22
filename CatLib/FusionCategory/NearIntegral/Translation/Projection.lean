/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:08:28 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.RepeatedProfile
public import CatLib.FusionCategory.Center.SubcategoryProjector

/-! # The dimension of the fixed space on the exceptional block -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 16000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 160
open InducedUnit CharacterProjector
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)


local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "u" => fusionUnitClass (C:=C) ℂ


include h in
theorem fixed_projection (hs : p.IsSpherical) :
    ∃ e : (W) ρ ⟶ (W) ρ, e ≫ e = e ∧
      (N : ℂ) * pivotalScalarTrace ℂ p ((W) ρ) e = x ^ 2 ∧
      ∀ (X : C) (t : X ⟶ (W) ρ), (∀ i : I, i ≠ ρ →
        t ≫ biproduct.ι (W) ρ ≫ (transferEnd ℂ p i.rep).f ≫ biproduct.π (W) ρ =
          pivotalDimension ℂ p i.rep • t) → t ≫ e = t := by
  obtain ⟨S,m⟩ := h
  have h : IsNearIntegralAt ℂ ρ := ⟨S,m⟩
  let χ := pivotalCharacter p
  let A := S.restrictedTransfer p χ
  have val : S.restrictedCodegree χ = (N : ℂ) := by
    have e : univ.filter S.mem = univ.erase ρ := by ext i; simp [m]
    rw [ClosedSimpleClasses.restrictedCodegree,e,Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have z := (mem_erase.mp hi).1
    simp only [χ,pivotalCharacter_of,h.pivotal_dimension p z,h.fusion_natural z,
      Complex.ofReal_natCast,Int.cast_pow,Int.cast_natCast]
  have sq : A ≫ A = (N : ℂ) • A := by
    rw [← val]
    apply S.restrictedTransfer_square
    intro i _
    unfold χ
    rw [pivotalCharacter_of,pivotalCharacter_of]
    exact congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm
  have comm : cut ρ ≫ A.f = A.f ≫ cut ρ := by
    change cut ρ ≫ (Center.forget C).map A = (Center.forget C).map A ≫ cut ρ
    unfold A ClosedSimpleClasses.restrictedTransfer
    rw [Functor.map_sum,Preadditive.comp_sum,Preadditive.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [Functor.map_smul,Linear.comp_smul,Linear.smul_comp]
    by_cases e : S.mem i
    · exact congrArg (_ • ·) (h.cut_transfer p ((m i).mp e))
    rw [ite_eq_right e,zero_smul,zero_smul]
  let B := biproduct.ι (W) ρ ≫ A.f ≫ biproduct.π (W) ρ
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast h.mass_positive.ne'
  refine ⟨(N : ℂ)⁻¹ • B,?_,?_,?_⟩
  · have mul : B ≫ B = (N : ℂ) • B := by
      have q : A.f ≫ A.f = (N : ℂ) • A.f := congrArg Center.Hom.f sq
      unfold cut at comm
      unfold B
      rw [Category.assoc,Category.assoc,← Category.assoc (biproduct.π (W) ρ),
        ← Category.assoc (biproduct.π (W) ρ ≫ biproduct.ι (W) ρ),comm,Category.assoc,← Category.assoc A.f,q]
      simp [Linear.comp_smul,Linear.smul_comp]
    rw [Linear.smul_comp,Linear.comp_smul,mul,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  · rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
    have d := diagonalTrace_mul p hs ρ A
    rw [show underlyingPivotalTrace ℂ p U A = G from S.restrictedTransfer_trace p χ hs] at d
    exact mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs) d
  · intro X t ht
    have q : t ≫ B = (N : ℂ) • t := by
      change t ≫ biproduct.ι (W) ρ ≫ (Center.forget C).map A ≫ biproduct.π (W) ρ = _
      rw [← val]
      unfold A ClosedSimpleClasses.restrictedTransfer ClosedSimpleClasses.restrictedCodegree
      rw [Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.comp_sum,
        sum_filter,Finset.sum_smul]
      refine sum_congr rfl fun i _ => ?_
      rw [Functor.map_smul,Linear.smul_comp,Linear.comp_smul,Linear.comp_smul]
      split
      · rename_i a
        change _ • (t ≫ _ ≫ (transferEnd ℂ p i.rep).f ≫ _) = _
        rw [show χ _ = _ from pivotalCharacter_of p i.rep,ht i ((m i).mp a),smul_smul,pow_two]
      rw [zero_smul,zero_smul]
    rw [Linear.comp_smul,q,smul_smul,inv_mul_cancel₀ nz,one_smul]

end CatLib.IsNearIntegralAt
