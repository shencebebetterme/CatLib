/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:38:30 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.HilbertExtension

/-! # Sixteen unitary modular extensions

Forgetting the dagger identifies the two marked quotients over a unitary
base. Pullback to a graded Hilbert model reduces the count in any object
and morphism universes to the count in standard universes.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace TensorCategory

open Fermionic GradedHilbert

/-- Every marked minimal extension class over a unitary super Witt model contains
a unitary representative. Forgetting unitarity therefore gives an equivalence. -/
def Mext.equivMinimal (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C] :
    Mext B.C ≃ MinimalMext B.C := by
  let := AdmitsFusion.ofExisting ℂ B.C
  let := UnitaryFusionCategory.ofExisting B.C
  exact forgetEquivOfModel ⟨B.base⟩ ⟨UnitaryModel.ofUnitary B.C⟩

/-- The equivalence forgets only the extra unitary structure on representatives. -/
theorem Mext.equivMinimal_apply_eq_iff (B : SuperWitt.Model ℂ) [CStarCategory B.C]
    [UnitaryMonoidalCategory B.C] (U : ModularExtension B.C) (E : MinimalExtension B.C) :
    equivMinimal B U.cls = E.cls ↔ LinearBraidedEquivalence.Over ℂ U.ι E.ι :=
  forget_eq_iff U E

variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [AdmitsFusion ℂ B] [DaggerCategory B] [DaggerLinear B]

/-- The forgetful map on a base with an algebraic unitary structure.
The given braiding need not be assumed unitary. -/
def Mext.forgetUnitary [IsUnitaryFusion B] (s : SuperCenter ℂ B) : Mext B ≃ MinimalMext B :=
  forgetEquivOfModel ⟨s⟩ (IsUnitaryFusion.unitaryModel B)

/-- The sixteen-fold way in arbitrary object and morphism universes. The choice
of positive twist on the base is unnecessary for counting marked extensions. -/
theorem card_mext_eq_sixteen_of_isSlightlyDegenerate [IsUnitaryFusion B]
    (h : IsSlightlyDegenerate ℂ B) :
    Nat.card (Mext B) = 16 := by
  obtain ⟨s⟩ := h
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := B)).some
  let := AdmitsFusion.withDuals ℂ B
  obtain ⟨V⟩ := IsUnitaryFusion.unitaryModel B
  let := V.braidedFusion
  let X : SuperWitt.Model ℂ := ⟨V.Category,s.postcomposeEquivalence V.braidedComparison.symm⟩
  exact (Nat.card_congr ((Mext.precompEquiv V.braidedComparison).trans (Mext.equivMinimal X))).trans
    (Extension.card X)

/-- A super-modular category has exactly sixteen unitary modular extension classes. -/
theorem card_mext_eq_sixteen [IsUnitaryBraidedFusion B] [RightRigidCategory B]
    (θ : 𝟭 B ≅ 𝟭 B) (h : IsSuperModular B θ) :
    Nat.card (Mext B) = 16 :=
  card_mext_eq_sixteen_of_isSlightlyDegenerate (SuperCenter.slightlyDegenerate_iff.mpr h.2.2)

end TensorCategory
end CatLib
