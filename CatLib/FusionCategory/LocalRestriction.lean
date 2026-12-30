/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:31:48 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.ExtensionLax
public import CatLib.TensorCategory.Condensation.Sequential

/-! # Restriction of local modules along algebra maps

The balancing quotient over the target algebra factors through the
quotient over the source. On local modules this makes restriction lax
braided, and the structural maps recover those of the forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u]

local notation "R" => restrictScalars u

/-- The lax tensor structure with algebra map as unit and the canonical
comparison of balanced tensor products as tensorator. -/
@[instance_reducible] def restrictScalarsLaxMonoidal : (R).LaxMonoidal := by
  letI : ((R) ⋙ forget A).LaxMonoidal := inferInstanceAs (forget B).LaxMonoidal
  let (X Y : LocalModules A) : Epi (μ (forget A) X Y) := by
    rw [forget_tensorator]
    infer_instance
  let (X Y Z : LocalModules A) : Epi (μ (forget A) X Y ▷ (forget A).obj Z) := by
    rw [forget_tensorator]
    infer_instance
  refine laxMonoidalOfComposite (R) (forget A)
    ((IsLocalModule A).homMk (RightModules.restrictUnit u))
    (fun X Y => (IsLocalModule A).homMk (RightModules.restrictScalarsTensorator u X.obj Y.obj))
    ?_ ?_
  · change ε (forget A) ≫ u = ε (forget B)
    rw [forget_ε, forget_ε, IsMonHom.one_hom]
  · intro X Y
    change μ (forget A) ((R).obj X) ((R).obj Y) ≫ _ = μ (forget B) X Y
    rw [forget_tensorator, forget_tensorator]
    exact RightModules.tensorQuotient_desc _ _ _ (RightModules.restrict_balanced u X.obj Y.obj)

attribute [local instance] restrictScalarsLaxMonoidal

theorem restrictScalars_unit : (forget A).map (ε (R)) = u := rfl

@[reassoc] theorem restrictScalars_tensor (M N : LocalModules B) :
    μ (forget A) ((R).obj M) ((R).obj N) ≫ (forget A).map (μ (R) M N) =
       μ (forget B) M N := by
  rw [forget_tensorator, forget_tensorator]
  exact RightModules.tensorQuotient_desc _ _ _ (RightModules.restrict_balanced u M.obj N.obj)

/-- Locality makes the comparison of balanced tensors respect both braidings. -/
@[instance_reducible] def restrictScalarsLaxBraided : (R).LaxBraided where
  braided M N := by
    let U := forget A
    have : Epi (μ U ((R).obj M) ((R).obj N)) := by
      rw [forget_tensorator]
      infer_instance
    apply U.map_injective
    apply (cancel_epi (μ U ((R).obj M) ((R).obj N))).mp
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, restrictScalars_tensor,
      Functor.LaxBraided.braided_assoc, restrictScalars_tensor]
    exact Functor.LaxBraided.braided (F := forget B) M N

end CatLib.LocalModules
