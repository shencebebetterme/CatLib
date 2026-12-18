/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:36:33 +08:00
-/
module

public import CatLib.FusionRing.CharacterOrbit
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Grading.PointedCentralizer
public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Linear independence of simple Perron dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "f" => fusionFPDim ℂ

/-- The character criterion for transitivity makes sense without a braiding. -/
def Independent (C : Type*) [Category* C] [FusionCategory ℂ C] : Prop :=
  LinearIndependent ℤ (fun i : SimpleClass C => (fusionFPDim ℂ i.rep:ℂ))

namespace Independent
variable (h : Independent C)
include h

theorem dual (i : L) : fusionDualClass ℂ i = i := by
  apply LinearIndependent.injective h
  let := simple_rightDual ℂ i.rep
  exact congrArg Complex.ofReal ((fusionFPDim_iso ℂ (SimpleClass.repOfIso (i.repᘁ : C))).trans
    (fusionFPDim_dual_rep ℂ i))

theorem integral (i : L) {z : ℤ} (e : f i.rep = z) : i = u := by
  let := SimpleClass.fintype ℂ C
  let c := fun k : L => (if k = i then (1:ℤ) else 0) - (if k = u then z else 0)
  have a : ∑ k, c k • (f k.rep:ℂ) = 0 := by
    have b : f (u).rep = 1 := by rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
    simp [c,sub_smul,ite_smul,Finset.sum_sub_distrib,b,e]
  by_contra ne
  have b := Fintype.linearIndependent_iff.mp h c a i
  simp [c,ne] at b

theorem invertible (i : L) (hi : IsTensorInvertible i.rep) : i = u :=
  h.integral i (z := 1) (by simpa using fusionFPDim_rep_of_invertible ℂ i hi)

variable [Fintype (SimpleClass C)]

theorem subcategory (S : ClosedSimpleClasses ℂ C) : Independent S.Category := by
  let g := fun i : SimpleClass S.Category => (S.simpleEquiv i).val
  have inj : Function.Injective g := Subtype.val_injective.comp S.simpleEquiv.injective
  have eq (i : SimpleClass S.Category) : f i.rep = f (g i).rep := by
    rw [S.fpDim_obj,fusionFPDim_iso ℂ (S.underlyingRepIso i).symm]
  unfold Independent
  simp_rw [eq]
  exact LinearIndependent.comp h g inj

omit [Fintype (SimpleClass C)] in
theorem all_characters (ψ : GrothendieckRing C →+* ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i : L, σ (f i.rep:ℂ) = ψ (GrothendieckRing.of i.rep) := by
  let := SimpleClass.fintype ℂ C
  let χ := Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
  have lin : LinearIndependent ℤ fun i => χ (simpleBasis ℂ i) := by
    simpa [χ] using (show LinearIndependent ℤ (fun i : L => (f i.rep:ℂ)) from h)
  obtain ⟨σ,eq⟩ := (CharacterOrbit.full (simpleBasis ℂ) χ lin).2 ψ
  exact ⟨σ,fun i => by simpa [χ] using DFunLike.congr_fun eq (GrothendieckRing.of i.rep)⟩

theorem integral_trivial : integralClasses ℂ C = ClosedSimpleClasses.trivial ℂ := by
  apply le_antisymm _ (trivial_le _)
  rintro i ⟨z,hz⟩
  exact h.integral i hz
end Independent

end CatLib.Transitive
