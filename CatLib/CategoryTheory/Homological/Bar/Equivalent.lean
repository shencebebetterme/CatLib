/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:54:47 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Adjoint
public import CatLib.CategoryTheory.Homological.Bar.Bifunctor

/-! # Changing the category over a fixed base in a bar complex
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] {M : Type*} [Category* M]
  {U : C ⥤ M} {V : D ⥤ M} {L : M ⥤ C} {R : M ⥤ D}
  (a : L ⊣ U) (b : R ⊣ V) (e : C ≌ D) (u : U ≅ e.functor ⋙ V)
local notation "E" => CategoryTheory.Equivalence.functor e

/-- The canonical map between free objects in equivalent presentations. -/
def freeComparison (X : M) : R.obj X ⟶ (E).obj (L.obj X) :=
  (b.homEquiv _ _).symm (a.unit.app X ≫ u.hom.app (L.obj X))

theorem homEquiv_freeComparison (X : M) :
    b.homEquiv _ _ (freeComparison a b e u X) = a.unit.app X ≫ u.hom.app (L.obj X) :=
  (b.homEquiv _ _).apply_symm_apply _

theorem freeComparison_natural {X Y : M} (f : X ⟶ Y) :
    R.map f ≫ freeComparison a b e u Y =
      freeComparison a b e u X ≫ (E).map (L.map f) := by
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_left, b.homEquiv_naturality_right, homEquiv_freeComparison,
    homEquiv_freeComparison, assoc]
  change (𝟭 M).map f ≫ _ = _ ≫ u.hom.app _ ≫ ((E) ⋙ V).map _
  rw [← u.hom.naturality, ← assoc, a.unit.naturality]
  rw [assoc]
  rfl

instance freeComparison_isIso (X : M) : IsIso (freeComparison a b e u X) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let Z := e.inverse.obj N
  let j : (E).obj Z ≅ N := e.counitIso.app N
  let i : (L.obj X ⟶ Z) ≃ ((E).obj (L.obj X) ⟶ N) :=
    e.fullyFaithfulFunctor.homEquiv.trans ((Iso.refl _).homCongr j)
  let c := (a.homEquiv X Z).trans ((Iso.refl _).homCongr (u.app Z ≪≫ V.mapIso j))
  apply (i.bijective_comp _).mp
  apply (Equiv.comp_bijective _ (b.homEquiv X N)).mp
  suffices (fun f => b.homEquiv X N (freeComparison a b e u X ≫ i f)) = c by
    change Function.Bijective (fun f => b.homEquiv X N (freeComparison a b e u X ≫ i f))
    rw [this]
    exact c.bijective
  funext f
  rw [b.homEquiv_naturality_right, homEquiv_freeComparison]
  change (a.unit.app X ≫ u.hom.app _) ≫ V.map (𝟙 _ ≫ (E).map f ≫ j.hom) =
    𝟙 _ ≫ a.homEquiv X Z f ≫ (u.hom.app Z ≫ V.map j.hom)
  rw [id_comp, id_comp, V.map_comp, assoc, Adjunction.homEquiv_unit, assoc]
  exact congrArg (a.unit.app X ≫ ·) (u.hom.naturality_assoc f (V.map j.hom)).symm

theorem freeComparison_counit (X : C) :
    R.map (u.inv.app X) ≫ freeComparison a b e u (U.obj X) ≫ (E).map (a.counit.app X) =
      b.counit.app ((E).obj X) := by
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_left, b.homEquiv_naturality_right, homEquiv_freeComparison,
    assoc]
  change u.inv.app X ≫ a.unit.app (U.obj X) ≫ u.hom.app _ ≫ ((E) ⋙ V).map _ = _
  rw [← u.hom.naturality, ← assoc (a.unit.app _), a.right_triangle_components]
  change u.inv.app X ≫ 𝟙 _ ≫ u.hom.app X = b.homEquiv _ ((E).obj X) (b.counit.app _)
  rw [id_comp, u.inv_hom_id_app, Adjunction.homEquiv_unit, b.right_triangle_components]
  rfl

/-- Interchange between the comonads of two adjunctions presenting the same
category over the base. -/
def equivalent : Interchange a.counit b.counit (E) where
  iso := NatIso.ofComponents
    (fun X => R.mapIso (u.app X).symm ≪≫ asIso (freeComparison a b e u (U.obj X))) (by
      intro X Y f
      change R.map (((E) ⋙ V).map f) ≫ R.map (u.inv.app Y) ≫ freeComparison a b e u _ =
        (R.map (u.inv.app X) ≫ freeComparison a b e u _) ≫ (E).map (L.map (U.map f))
      rw [← assoc, ← R.map_comp, u.inv.naturality, R.map_comp, assoc, assoc,
        freeComparison_natural])
  counit X := by
    exact (assoc _ _ _).trans (freeComparison_counit a b e u X)

/-- Transport bar cochains through an equivalence over the base.
Both coefficient identifications are independent. -/
def equivalentIso [Preadditive C] [Preadditive D] (k : Type*) [CommRing k]
    [Linear k C] [Linear k D] [e.functor.Additive] [e.functor.Linear k]
    (X Y : C) {Z W : D} (i : (E).obj X ≅ Z) (j : (E).obj Y ≅ W) :
    complex a.counit X k Y ≅ complex b.counit Z k W :=
  (bifunctor a.counit k).mapIso (Iso.prod (Iso.refl (Opposite.op X)) (e.unitIso.app Y)) ≪≫
    (equivalent a b e u).adjointIso k e.toAdjunction X ((E).obj Y) ≪≫
    (bifunctor b.counit k).mapIso (Iso.prod i.symm.op j)

end CatLib.Bar
