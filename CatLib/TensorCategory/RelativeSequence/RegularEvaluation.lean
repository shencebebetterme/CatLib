/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:46:28 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Duality
public import CatLib.TensorCategory.Module.DualExactAction

/-! # A regular orbit for the dual of the regular module -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category.{v} C] [Category.{v} D] [FiniteTensorCategory k C] [FiniteTensorCategory k D]
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
/-- For the regular module the evaluation model identifies the orbit at
the unit with an equivalence on objects. Faithfulness and equality of
Hom dimensions suffice, so the comparisons need no naturality hypothesis. -/
theorem DualModel.regular [MonoidalLeftAction D C] [LinearModuleCategory D C k]
    (d : DualModel k C C D)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (d.equiv.functor.obj X).unmop.obj.toFunctor.obj x)) :
    (actionRight D (𝟙_ C)).Full ∧ (actionRight D (𝟙_ C)).Faithful := by
  let := RingCategory.simpleUnit (C := C) k
  let := RingCategory.simpleUnit (C := D) k
  let R := actionRight D (𝟙_ C)
  let : R.Additive := Functor.additive_of_preserves_binary_products _
  let : R.Faithful := faithful_of_detects_zero R
    (actionRight_detects_zero (C := D) _ (Simple.not_isZero _))
  let := d.additive
  let := d.linear
  let E := d.equiv.trans ((unmopEquiv _).trans (RightExactModuleFunctor.regularEquivalence k C C))
  have iso (X : D) : R.obj X ≅ E.functor.obj X := (ev X (𝟙_ C)).some
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.functor.Linear k := by
    constructor
    intro X Y f a
    change ((d.equiv.functor.map (a • f)).unmop.hom.hom.app (𝟙_ C)) = _
    rw [Functor.map_smul]
    rfl
  refine ⟨⟨fun {X Y} f => ?_⟩,inferInstanceAs R.Faithful⟩
  have a : Module.finrank k (X ⟶ Y) = Module.finrank k (R.obj X ⟶ R.obj Y) := by
    rw [(Linear.homCongr k (iso X) (iso Y)).finrank_eq]
    exact (LinearEquiv.ofBijective (E.functor.mapLinearMap k (X := X) (Y := Y))
      E.fullyFaithfulFunctor.homEquiv.bijective).finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := R.mapLinearMap k) a).mp R.map_injective f
end CatLib.RelativeSequence
