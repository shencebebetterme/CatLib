/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:12:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.DeligneMonoidalDescent
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Descent of braiding compatibility

The braiding equation is an equality of transformations of separately
right exact bifunctors. Testing it on two exterior products reduces it to
the braiding equations for the exterior functor and its given restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory (C × D)] [MonoidalCategory P] [RigidCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)
variable [T.tensor.obj.Monoidal] (F : P ⥤ A) [F.Linear k] [PreservesFiniteColimits F]
    (G : C × D ⥤ A) [G.Monoidal] (e : T.tensor.obj ⋙ F ≅ G)
local notation "rex" => rightExactLinear k P A

variable [BraidedCategory (C × D)] [BraidedCategory P] [BraidedCategory A]

/-- Naturality of the braiding in its two arguments. -/
def tensorBraiding (B : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B] :
    curriedTensor B ⟶ (curriedTensor B).flip where
  app x := {
    app y := (β_ x y).hom
    naturality _ _ f := BraidedCategory.braiding_naturality_right x f }
  naturality _ _ f := NatTrans.ext (funext fun y => BraidedCategory.braiding_naturality_left f y)

section
variable (hJ : ∀ x y, μ T.tensor.obj x y ≫ T.tensor.obj.map (β_ x y).hom =
    (β_ (T.tensor.obj.obj x) (T.tensor.obj.obj y)).hom ≫ μ T.tensor.obj y x)
    (hG : ∀ x y, μ G x y ≫ G.map (β_ x y).hom =
    (β_ (G.obj x) (G.obj y)).hom ≫ μ G y x)

include hJ hG in
theorem braid_on_exterior (x y : C × D) :
    letI := T.monoidalOfExterior F G e
    μ F (T.tensor.obj.obj x) (T.tensor.obj.obj y) ≫ F.map (β_ (T.tensor.obj.obj x) (T.tensor.obj.obj y)).hom =
      (β_ (F.obj (T.tensor.obj.obj x)) (F.obj (T.tensor.obj.obj y))).hom ≫ μ F (T.tensor.obj.obj y) (T.tensor.obj.obj x) := by
  let := T.monoidalOfExterior F G e
  have j : δ T.tensor.obj x y ≫ (β_ (T.tensor.obj.obj x) (T.tensor.obj.obj y)).hom =
      T.tensor.obj.map (β_ x y).hom ≫ δ T.tensor.obj y x := by
    apply (cancel_epi (μ T.tensor.obj x y)).mp
    rw [← Category.assoc, μ_δ, Category.id_comp, ← Category.assoc, hJ, Category.assoc,
      μ_δ, Category.comp_id]
  rw [monoidalOfExterior_μ, monoidalOfExterior_μ]
  have n := e.inv.naturality (β_ x y).hom
  change G.map (β_ x y).hom ≫ e.inv.app (y ⊗ x) = e.inv.app (x ⊗ y) ≫ F.map (T.tensor.obj.map (β_ x y).hom) at n
  simp only [Category.assoc]
  rw [← F.map_comp, j, F.map_comp, ← reassoc_of% n, reassoc_of% hG x y,
    BraidedCategory.braiding_naturality_assoc]
  rfl

/-- The descended comparison intertwines braidings when the two functors on
the exterior product do. The two displayed premises allow different
specified braidings on the same underlying category. -/
@[instance_reducible] def braidedOfExterior : F.Braided := by
  let := T.monoidalOfExterior F G e
  let t := (Functor.curriedTensorPreIsoPost F).hom
  let p := (postcompose₂.obj F).map (tensorBraiding P)
  let a := t ≫ p
  let q := (((whiskeringLeft₂ A).obj F).obj F).map (tensorBraiding A)
  let b := q ≫ (flipFunctor P P A).map t
  have eq : a = b := T.hom₂_ext (tensorPre_bilinear F)
    ⟨(tensorPost_bilinear F).2, (tensorPost_bilinear F).1⟩
      (fun x y => T.braid_on_exterior F G e hJ hG x y)
  exact { (inferInstance : F.Monoidal) with
    braided := fun x y => NatTrans.congr_app (NatTrans.congr_app eq x) y }

end
end CatLib.DeligneTensorProduct
