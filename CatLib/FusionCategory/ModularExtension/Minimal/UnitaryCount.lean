/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:38:30 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryTransport
public import CatLib.FusionCategory.Fermionic.UnitaryClasses

/-! # Sixteen unitary modular extensions

The marked unitary closures supply a unitary representative for every algebraic
class over a unitary super Witt model. Changing universes on the base and on
the targets gives the same count for any unitary slightly degenerate category.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace TensorCategory

open Fermionic

/-- Every marked minimal extension class over a unitary super Witt model contains
a unitary representative. Forgetting unitarity therefore gives an equivalence. -/
def Mext.equivMinimal (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C] :
    Mext B.C ≃ MinimalMext B.C :=
  Setoid.quotientKerEquivOfSurjective ModularExtension.minimalClass (by
    intro x
    obtain ⟨y,rfl⟩ := (UnitaryClosure.forget_bijective (B := B)).surjective x
    induction y using Quotient.ind with
    | _ U =>
      exact ⟨.ofUnitary U.i.F U.toExtension.isMinimalExtension, Quotient.sound (.refl _)⟩)

/-- The equivalence forgets only the extra unitary structure on representatives. -/
theorem Mext.equivMinimal_apply_eq_iff (B : SuperWitt.Model ℂ) [CStarCategory B.C]
    [UnitaryMonoidalCategory B.C] (U : ModularExtension B.C) (E : MinimalExtension B.C) :
    equivMinimal B U.cls = E.cls ↔ LinearBraidedEquivalence.Over ℂ U.ι E.ι :=
  MinimalMext.mk_eq_iff (M := .ofFunctor U.ι U.isMinimalExtension) (N := E)

variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [AdmitsFusion ℂ B] [DaggerCategory B] [DaggerLinear B]
    [IsUnitaryBraidedFusion B]

/-- The sixteen-fold way in arbitrary object and morphism universes. The choice
of positive twist on the base is unnecessary for counting marked extensions. -/
theorem card_mext_eq_sixteen_of_isSlightlyDegenerate (h : IsSlightlyDegenerate ℂ B) :
    Nat.card (Mext B) = 16 := by
  obtain ⟨s⟩ := h
  obtain ⟨D, cat, fus, c, u, ⟨e⟩⟩ :=
    IsUnitaryBraidedFusion.exists_model.{1,0} (D := B)
  let X : SuperWitt.Model ℂ := ⟨D, s.postcomposeEquivalence e⟩
  exact (Nat.card_congr ((Mext.precompEquiv e).symm.trans (Mext.equivMinimal X))).trans
    (Extension.card X)

/-- A super-modular category has exactly sixteen unitary modular extension classes. -/
theorem card_mext_eq_sixteen [RightRigidCategory B] (θ : 𝟭 B ≅ 𝟭 B) (h : IsSuperModular B θ) :
    Nat.card (Mext B) = 16 :=
  card_mext_eq_sixteen_of_isSlightlyDegenerate (SuperCenter.slightlyDegenerate_iff.mpr h.2.2)

end TensorCategory
end CatLib
