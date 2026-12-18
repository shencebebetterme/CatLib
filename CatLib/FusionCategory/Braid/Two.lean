/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:18:37 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Split
public import CatLib.FusionCategory.Pointed.BraidImage
public import CatLib.FusionCategory.Witt.IntegralBraided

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
  obtain ⟨g,hg,ng,⟨u⟩,b,tr,fix⟩ := common_boson s hn
  let A := 𝟙_ C ⊞ g.rep
  have ne : ¬ Nonempty (g.rep ≅ 𝟙_ C) := by
    rintro ⟨iso⟩
    apply ng
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr
      ⟨iso ≪≫ (fusionUnitClassRepIso ℂ).symm⟩
  let : MonObj A := BosonAlgebra.algebra u b
  have et : IsConnectedEtaleAlgebraObject ℂ A := BosonAlgebra.connectedEtale u b ne
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  let := RightModules.braidedOfTransparent A (transparent_sum tr)
  let B := BraidedFusionCategory.ofExisting ℂ (RightModules A)
  let F := (rightModuleMonad A).free
  let : F.Braided := RightModules.freeBraidedOfTransparent A (transparent_sum tr)
  let := faithful_of_fusionTensorFunctor ℂ F
  refine ⟨RightModules A,inferInstance,B,F,⟨inferInstance⟩,inferInstance,?_⟩
  apply pointed_target s F
  · intro M
    obtain ⟨r⟩ := RightModules.nonempty_freeRetract et.1.2 M
    exact ⟨M.A,M,r.i,𝟙 _,inferInstance,inferInstance⟩
  · intro i hi h
    have dim : Module.finrank ℂ (F.obj i.rep ⟶ F.obj i.rep) = 2 :=
      fixed_end (k := ℂ) (fix i hi).some
    rw [finrank_endomorphism_simple_eq_one ℂ] at dim
    contradiction

include s in
/-- Naidu–Rowell, Theorem 1.1(i) and Corollary 4.3, without requiring
self-duality. This includes arbitrary direct sums of simple objects. -/
theorem propertyF : PropertyF C := by
  by_cases nil : IsNilpotentFusion C
  · exact (groupTheoretical_of_integral_nilpotent_braided s.integral nil).propertyF
  obtain ⟨D,c,br,F,⟨b⟩,faith,pt⟩ := pointed_quotient s nil
  exact PropertyF.of_faithful F (groupTheoretical_of_pointed ℂ D pt).propertyF

end CatLib.DegreeTwo
