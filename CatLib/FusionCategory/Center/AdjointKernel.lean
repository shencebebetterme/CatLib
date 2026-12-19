/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:34:50 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterKernel
public import CatLib.FusionCategory.Center.CharacterDescent

/-! # Burciu’s adjoint kernel identity characterizes pseudo-unitarity -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing ModularDimension
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C := C)
local notation "D" => fusionGlobalFPDim (C := C) ℂ
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (χ : GrothendieckRing C →+* ℂ) (b : SimpleClass (Center C))
    (row : χ.comp forgetRingHom = hopfLinkCharacter r b)
local notation "S" => centerNormalizedS p r
local notation "u" => fusionUnitClass (C := Center C) ℂ
set_option quotPrecheck false
local notation "g" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
set_option backward.isDefEq.respectTransparency false

/-- The two sets in Burciu (6.8) agree, read via the pullback of characters. -/
def KernelIdentity : Prop :=
  ∀ ψ : K →+* ℂ, ψ (V) = (fusionFPCharacter ℂ (V) : ℂ) ↔
    ∃ j : L, IsTensorInvertible j.rep ∧
      0 < Module.finrank ℂ (j.rep ⟶ centralInductionObj ℂ (𝟙_ C)) ∧
      ψ.comp forgetRingHom = hopfLinkCharacter r j

include hs ht

/-- The Perron character alone detects the missing hypothesis of (6.8). -/
theorem perron_obstruction (inv : IsTensorInvertible b.rep)
    (e : (Complex.ofRealHom.comp (fusionFPCharacter ℂ)).comp forgetRingHom =
      hopfLinkCharacter r b) : IsPseudoUnitary C := by
  let w := simpleDoubleDualIso (C := C) ℂ
  refine ⟨w,?_⟩
  rw [intrinsic_eq_spherical w p hs,← invertible_value p hs r ht _ b e inv]
  change (fusionFPCharacter ℂ (V) : ℂ) = _
  rw [fp_average]

theorem identity_iff : KernelIdentity r ↔ IsPseudoUnitary C := by
  refine ⟨fun h => ?_,fun pu ψ => kernel_iff p hs r ht ψ pu⟩
  obtain ⟨j,inv,_,e⟩ := (h (Complex.ofRealHom.comp (fusionFPCharacter ℂ))).mp rfl
  exact perron_obstruction p hs r ht j inv e

/-- Every supported invertible row descends to exactly one character of the base. -/
theorem supported_descent (inv : IsTensorInvertible b.rep)
    (m : 0 < Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C))) :
    ∃! ψ : K →+* ℂ, ψ.comp forgetRingHom = hopfLinkCharacter r b := by
  rw [vacuum_induction] at m
  obtain ⟨e⟩ := underlying_unit b inv m
  apply row_unique p hs r ht
  rw [vacuum_eq,(Linear.homCongr ℂ (Iso.refl (𝟙_ C)) e).finrank_eq]
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  simp [finrank_hom_simple_simple]

end CatLib.FusionCenter.Restriction
