/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:35:18 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SurfaceModels
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.Models.GradedHilbert.BraidedTransport

/-! # Unitary presentations of nondegenerate braided fusion categories

A compatible dagger on a fixed model gives a Hilbert presentation.
Conversely a presentation supplies a standard Witt model with its own
dagger and a braided equivalence to the prescribed category.

The definition `HasUnitary` and the model and product constructions
come from `CatLib.FusionCategory.Fermionic.UnitaryExtension`,
copyright 2026 Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

namespace Witt
variable {X Y : Model ℂ}

/-- Compatibility with the existing fusion and braiding data on the model.
Every such braiding is automatically unitary. -/
def HasUnitary (X : Witt.Model ℂ) : Prop :=
  ∃ _c : CStarCategory X.C, UnitaryMonoidalCategory X.C

theorem unitary_model {X : NondegenerateBraidedFusion ℂ} {C : Type 1} [Category.{0} C] [UnitaryFusionCategory C]
    [BraidedCategory C] (e : LinearBraidedEquivalence ℂ C X.C) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Nonempty (LinearBraidedEquivalence ℂ X.C U.C) := by
  let n := X.nd.of_equivalence e.symm.equiv.functor
  exact ⟨Witt.ofCategory ℂ C n,⟨inferInstanceAs (CStarCategory C),
    inferInstanceAs (UnitaryMonoidalCategory C)⟩,⟨e.symm⟩⟩

theorem HasUnitary.tensor (x : HasUnitary X) (y : HasUnitary Y) : HasUnitary (X.tensor Y) := by
  obtain ⟨c,u⟩ := x
  obtain ⟨d,v⟩ := y
  let := UnitaryFusionCategory.ofExisting X.C
  let := UnitaryFusionCategory.ofExisting Y.C
  let t := DeligneTensorProduct.unitaryProduct X.C Y.C
  exact ⟨t.cstar,t.unitaryMonoidal⟩

theorem HasUnitary.unitaryModel (x : HasUnitary X) : Nonempty (UnitaryModel X.C) := by
  obtain ⟨c,u⟩ := x
  let := UnitaryFusionCategory.ofExisting X.C
  exact ⟨UnitaryModel.ofUnitary X.C⟩

theorem HasUnitary.pseudoUnitary (x : HasUnitary X) : IsPseudoUnitary X.C :=
  x.unitaryModel.some.pseudoUnitary

end Witt

namespace NondegenerateBraidedFusion
variable (X : NondegenerateBraidedFusion ℂ)

theorem unitaryModel_iff_exists_wittModel :
    Nonempty (UnitaryModel X.C) ↔
      ∃ M : Witt.Model ℂ, Witt.HasUnitary M ∧
        Nonempty (LinearBraidedEquivalence ℂ X.C M.C) := by
  constructor
  · rintro ⟨V⟩
    let := V.braiding
    exact Witt.unitary_model (X := X) V.braidedComparison
  · rintro ⟨M,u,e⟩
    exact ((isBraidedEquivalent_iff_nonempty ℂ X.C M.C).mpr e).isTensorEquivalent.unitaryModel_iff.mpr
      u.unitaryModel

end NondegenerateBraidedFusion
end CatLib
