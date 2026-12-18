/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:06:48 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Lift

/-! # The braided lax monoidal functor induced on Drinfeld centers

First restrict the tests of a half-braiding to the image of the strong
monoidal functor. The right adjoint to pushforward then supplies both the
new half-braiding and the lax structure. The crossing equation for the
counit implies braidedness by transposition.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace RelativeCenter
open TensorFunctor RelativeHalfBraiding
variable [ProjectionFormula a]

/-- Flake–Laugwitz–Posur, Theorem 4.10. -/
def induced : Center D ⥤ Center C := restrict F ⋙ (liftRight a).1

instance inducedLax : (induced a).LaxMonoidal := by
  let := (liftRight a).2.rightAdjointLaxMonoidal
  exact inferInstanceAs (restrict F ⋙ (liftRight a).1).LaxMonoidal

theorem induced_obj (X : Center D) : ((induced a).obj X).1 = R.obj X.1 := rfl

theorem induced_crossing (X : Center D) (Y : C) :
    (((induced a).obj X).2.β Y).hom =
      projRight a X.1 Y ≫ R.map (X.2.β (F.obj Y)).hom ≫ inv (projLeft a Y X.1) := rfl

theorem induced_map {X Y : Center D} (f : X ⟶ Y) :
    ((induced a).map f).f = R.map f.f := by
  change a.homEquiv _ _ ((a.homEquiv _ _).symm (𝟙 _) ≫ f.f) = _
  rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, id_comp]

theorem induced_ε : (ε (induced a)).f = a.homEquiv _ _ (η F) := by
  let := (liftRight a).2.rightAdjointLaxMonoidal
  let G := (liftRight a).1
  have e : ε (induced a) = ε G := by
    change ε G ≫ G.map (𝟙 _) = _
    rw [G.map_id, comp_id]
  rw [e]
  change ((liftRight a).2.homEquiv _ _ (η (push F))).f = _
  rw [Adjunction.homEquiv_unit]
  change (a.homEquiv _ _ (𝟙 _)) ≫
    (a.homEquiv _ _ ((a.homEquiv _ _).symm (𝟙 _) ≫ η F)) = _
  rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, id_comp,
    Adjunction.homEquiv_unit, R.map_id]
  erw [comp_id]
  rfl

theorem induced_μ (X Y : Center D) :
    (μ (induced a) X Y).f = productMap a X.1 Y.1 := by
  let := (liftRight a).2.rightAdjointLaxMonoidal
  let G := (liftRight a).1
  let P := (restrict F).obj X
  let Q := (restrict F).obj Y
  have e : μ (induced a) X Y = μ G P Q := by
    change μ G P Q ≫ G.map (𝟙 _) = _
    rw [G.map_id, comp_id]
  rw [e]
  let b := (liftRight a).2
  have h := congrArg RelativeCenter.Hom.f
    ((b.homEquiv _ _).symm_apply_apply
      (δ (push F) (G.obj P) (G.obj Q) ≫ (b.counit.app P ⊗ₘ b.counit.app Q)))
  change F.map (μ G P Q).f ≫ (b.counit.app (P ⊗ Q)).f =
    δ F (R.obj X.1) (R.obj Y.1) ≫ ((b.counit.app P).f ▷ F.obj (R.obj Y.1) ≫ X.1 ◁ (b.counit.app Q).f) at h
  unfold b at h
  rw [liftRight_counit, liftRight_counit, liftRight_counit] at h
  apply (a.homEquiv _ (X.1 ⊗ Y.1)).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, productMap_counit]
  rw [MonoidalCategory.tensorHom_def]
  exact h

instance inducedBraided : (induced a).LaxBraided where
  braided X Y := by
    apply Center.ext
    change (μ (induced a) X Y).f ≫ ((induced a).map (β_ X Y).hom).f =
      (rightCrossing a ((restrict F).obj X) (R.obj Y.1)).hom ≫ (μ (induced a) Y X).f
    rw [induced_μ, induced_μ, induced_map]
    apply (a.homEquiv _ (Y.1 ⊗ X.1)).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      F.map_comp, F.map_comp, assoc, assoc, productMap_counit]
    erw [a.counit.naturality, productMap_counit_assoc]
    apply (cancel_epi (μ F (R.obj X.1) (R.obj Y.1))).mp
    rw [μ_δ_assoc, MonoidalCategory.tensorHom_def, tensorHom_def', assoc]
    have h := rightCrossing_counit_assoc a ((restrict F).obj X) (R.obj Y.1)
      (a.counit.app Y.1 ▷ X.1)
    simp only [mapCrossing_hom, assoc] at h
    erw [h]
    exact congrArg (a.counit.app X.1 ▷ _ ≫ ·) (X.2.naturality (a.counit.app Y.1))

end RelativeCenter
end CatLib
