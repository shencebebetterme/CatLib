/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:30:25 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Braided.UnitAction
public import CatLib.FusionCategory.Pointed.Braided.IsometricAction
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # Recognizing equivariantizations from their action on the intrinsic group -/

@[expose] public section
namespace CatLib.PointedBraiding.IsometricAction
open CategoryTheory MonoidalCategory CategoricalGroupAction AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] [Fintype G] {H : Type} [CommGroup H] [Fintype H]
    {v : cocycles H ℂˣ} (K : IsometricAction G v)
    {D : Type*} [Category* D] [PointedFusionCategory ℂ D] [BraidedCategory D]
    [CategoricalGroupAction G D] [TensorGroupAction ℂ G D] [IsBraidedGroupAction G D]

theorem comparison_units (e : H ≃* (Skeleton D)ˣ)
    (iso : letI := finiteUnits ℂ D
           ∀ a, (fusionForm ℂ D).q (e a) = v.val.2 a a)
    (intertwines : ∀ g a, unitAction ℂ G D g (e a) = e (K.onDegrees g a)) :
    Nonempty (LinearBraidedEquivalence ℂ K.Model (EquivariantObject G D)) := by
  let := finiteUnits ℂ D
  refine K.comparison (fun a => rep (e a)) ((units_groupOfSimples ℂ D).comp_mulEquiv e)
    (fun a => ?_) (fun g a => ?_)
  · rw [← iso a]
    exact self_fusionForm ℂ D _
  · rw [← intertwines]
    exact ⟨unitActionIso ℂ G D _ _⟩

end CatLib.PointedBraiding.IsometricAction
