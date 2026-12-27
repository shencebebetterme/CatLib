/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:18:37 +08:00
-/
module

public import CatLib.FusionCategory.Braid.SmallNeutral

/-! # Property F for braided categories with simple dimensions one and two -/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory BraidedCategory Limits ArtinBraid
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

universe u
variable {C : Type u} [Category.{0} C] [BraidedFusionCategory ℂ C]
  (s : Small ℂ C)

include s in
/-- In the nonnilpotent case the free module functor at the common
transparent boson is a faithful braided functor to a pointed category. -/
theorem pointed_quotient (hn : ¬ IsNilpotentFusion C) :
    ∃ (D : Type u) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D)
      (F : C ⥤ D), Nonempty F.Braided ∧ F.Faithful ∧ IsPointedTensorCategory (C := D) := by
  obtain ⟨G,g,f,F,br,add,lin,full,faith,tr,pt⟩ := s.pointed_deequivariantization hn
  let A := (Deequivariantization.algebra F).X
  have et := Deequivariantization.functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  let := RightModules.braidedOfTransparent A tr
  let := RightModules.freeBraidedOfTransparent A tr
  exact ⟨RightModules A,inferInstance,BraidedFusionCategory.ofExisting ℂ _,(rightModuleMonad A).free,
    ⟨inferInstance⟩,faithful_of_fusionTensorFunctor ℂ _,pt⟩

include s in
/-- Naidu–Rowell, Theorem 1.1(i) and Corollary 4.3, without requiring
self-duality. This includes arbitrary direct sums of simple objects. -/
theorem propertyF : PropertyF C := s.groupTheoretical.propertyF

end CatLib.DegreeTwo
