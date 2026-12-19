/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeCancellation

/-! # Comparing invertible relative central objects with the ambient braiding -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory BraidedCategory Category RelativeHalfBraiding
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : D ⥤ C} [F.Monoidal] [F.Full] [F.Faithful] [BraidedCategory C]
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- The monoidal automorphism of the identity which changes the chosen
crossing of an invertible object into the ambient crossing. -/
def comparison (X : RelativeCenter F) (x : IsTensorInvertible X.1) : 𝟭 D ≅ 𝟭 D :=
  let := x.isEquivalence_tensorRight
  X.2.difference (fromBraiding F X.1)

theorem comparison_spec (X : RelativeCenter F) (x : IsTensorInvertible X.1) (V : D) :
    (X.2.β V).hom ≫ F.map ((X.comparison x).hom.app V) ▷ X.1 = (β_ X.1 (F.obj V)).hom := by
  let := x.isEquivalence_tensorRight
  exact X.2.difference_spec (fromBraiding F X.1) V

theorem comparison_unique (X : RelativeCenter F) (x : IsTensorInvertible X.1) (V : D)
    (f : V ⟶ V) (hf : (X.2.β V).hom ≫ F.map f ▷ X.1 = (β_ X.1 (F.obj V)).hom) :
    (X.comparison x).hom.app V = f := by
  let := x.isEquivalence_tensorRight
  apply F.map_injective
  apply (tensorRight X.1).map_injective
  exact (cancel_epi (X.2.β V).hom).mp ((X.comparison_spec x V).trans hf.symm)

variable {X Y : RelativeCenter F} (x : IsTensorInvertible X.1) (y : IsTensorInvertible Y.1)

theorem comparison_iso (e : X ≅ Y) (V : D) :
    (X.comparison x).hom.app V = (Y.comparison y).hom.app V := by
  apply X.comparison_unique x
  let : IsIso e.hom.f := show IsIso ((forget F).map e.hom) from inferInstance
  apply (cancel_mono (F.obj V ◁ e.hom.f)).mp
  rw [assoc,← whisker_exchange,← assoc,← e.hom.comm,assoc,comparison_spec,
    braiding_naturality_left]

theorem comparison_tensor (V : D) :
    ((X ⊗ Y).comparison (x.tensor y)).hom.app V =
      (Y.comparison y).hom.app V ≫ (X.comparison x).hom.app V := by
  apply (X ⊗ Y).comparison_unique
  have h := tensor_change X.2 (fromBraiding F X.1) Y.2 (fromBraiding F Y.1)
    V _ _ (X.comparison_spec x V) (Y.comparison_spec y V)
  change _ = (β_ (X.1 ⊗ Y.1) (F.obj V)).hom
  rw [braiding_tensor_left_hom]
  exact h.symm

end CatLib.RelativeCenter
