/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:42:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationUnit
public import Mathlib.CategoryTheory.Equivalence

/-!
# Tensor comparisons before the pentagon

A comparison `F(X) ⊗ F(Y) ≅ F(X ⊗ Y)` can intertwine two natural
reassociations without either category having units. Such comparisons
compose, reverse along equivalences, and reflect pentagons along faithful
functors. This lets one check coherence on a full subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C H K : Type*} [Category* C] [Category* H] [Category* K]

/-- Forget the units and the pentagon of a monoidal category. -/
def ofMonoidal (C : Type*) [Category* C] [MonoidalCategory C] : TensorReassociation C where
  tensor X Y := X ⊗ Y
  map f g := f ⊗ₘ g
  map_id := id_tensorHom_id
  map_comp := tensorHom_comp_tensorHom
  α X Y Z := (α_ X Y Z).hom
  naturality := associator_naturality

/-- The tensorator and its two compatibility laws, before any unit is chosen. -/
structure Comparison (A : TensorReassociation C) (D : TensorReassociation H) (F : C ⥤ H) where
  μ (X Y : C) : D.tensor (F.obj X) (F.obj Y) ≅ F.obj (A.tensor X Y)
  natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    D.map (F.map f) (F.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ F.map (A.map f g)
  assoc (X Y Z : C) :
    D.right (μ X Y).hom (F.obj Z) ≫ (μ (A.tensor X Y) Z).hom ≫ F.map (A.α X Y Z) =
      D.α (F.obj X) (F.obj Y) (F.obj Z) ≫ D.left (F.obj X) (μ Y Z).hom ≫
        (μ X (A.tensor Y Z)).hom

namespace Comparison
variable {A : TensorReassociation C} {D : TensorReassociation H} {E : TensorReassociation K}
    {F : C ⥤ H} {G : H ⥤ K} (p : A.Comparison D F) (q : D.Comparison E G)
attribute [reassoc] natural assoc

@[reassoc] theorem natural_left (X : C) {Y Z : C} (g : Y ⟶ Z) :
    D.left (F.obj X) (F.map g) ≫ (p.μ X Z).hom = (p.μ X Y).hom ≫ F.map (A.left X g) := by
  simpa only [Functor.map_id] using p.natural (𝟙 X) g

@[reassoc] theorem natural_right {X Y : C} (f : X ⟶ Y) (Z : C) :
    D.right (F.map f) (F.obj Z) ≫ (p.μ Y Z).hom = (p.μ X Z).hom ≫ F.map (A.right f Z) := by
  simpa only [Functor.map_id] using p.natural f (𝟙 Z)

/-- Compose tensorators by `μ_G ≫ G(μ_F)`. -/
def comp : A.Comparison E (F ⋙ G) where
  μ X Y := q.μ _ _ ≪≫ G.mapIso (p.μ X Y)
  natural f g := by
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, q.natural_assoc,
      Category.assoc, ← G.map_comp, p.natural]
  assoc X Y Z := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      E.right_comp, E.left_comp, Category.assoc, q.natural_right_assoc, q.natural_left_assoc,
      ← G.map_comp, p.assoc]
    rw [G.map_comp, q.assoc_assoc]

include p in
/-- Reflection needs just the one pentagon on the images of the four objects. -/
theorem pentagon [F.Faithful] (W X Y Z : C)
    (h : D.right (D.α (F.obj W) (F.obj X) (F.obj Y)) (F.obj Z) ≫
        D.α (F.obj W) (D.tensor (F.obj X) (F.obj Y)) (F.obj Z) ≫
        D.left (F.obj W) (D.α (F.obj X) (F.obj Y) (F.obj Z)) =
      D.α (D.tensor (F.obj W) (F.obj X)) (F.obj Y) (F.obj Z) ≫
        D.α (F.obj W) (F.obj X) (D.tensor (F.obj Y) (F.obj Z))) :
    A.right (A.α W X Y) Z ≫ A.α W (A.tensor X Y) Z ≫ A.left W (A.α X Y Z) =
      A.α (A.tensor W X) Y Z ≫ A.α W X (A.tensor Y Z) := by
  apply F.map_injective
  have e (X Y : C) (T : H) : IsIso (D.right (p.μ X Y).hom T) :=
    (D.tensorRight T).map_isIso _
  have i (X Y : C) (S T : H) : IsIso (D.right (D.right (p.μ X Y).hom S) T) :=
    (D.tensorRight T).map_isIso _
  apply (cancel_epi (p.μ (A.tensor (A.tensor W X) Y) Z).hom).mp
  apply (cancel_epi (D.right (p.μ (A.tensor W X) Y).hom (F.obj Z))).mp
  apply (cancel_epi (D.right (D.right (p.μ W X).hom (F.obj Y)) (F.obj Z))).mp
  have r := congrArg (fun f => D.right f (F.obj Z)) (p.assoc W X Y)
  have l := congrArg (D.left (F.obj W)) (p.assoc X Y Z)
  simp only [D.right_comp, D.left_comp] at r l
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← p.natural_right_assoc,
    reassoc_of% r, p.assoc_assoc, D.naturality_middle_assoc, ← p.natural_left, reassoc_of% l,
    reassoc_of% h, p.assoc_assoc, D.naturality_first_assoc, ← D.exchange_assoc, p.assoc,
    D.naturality_last_assoc]

section Inverse
variable {J : H ⥤ C} (e : J ⋙ F ≅ 𝟭 H) (ff : F.FullyFaithful)

/-- Reverse the tensor comparison using the counit `J ⋙ F ≅ 𝟭 H`. -/
def inverseIso (X Y : H) : A.tensor (J.obj X) (J.obj Y) ≅ J.obj (D.tensor X Y) :=
  ff.preimageIso ((p.μ _ _).symm ≪≫ (D.tensorRight (F.obj (J.obj Y))).mapIso (e.app X) ≪≫
    (D.tensorLeft X).mapIso (e.app Y) ≪≫ (e.app (D.tensor X Y)).symm)

@[reassoc] theorem inverseIso_eq (X Y : H) :
    (p.μ (J.obj X) (J.obj Y)).hom ≫ F.map (p.inverseIso e ff X Y).hom ≫
      e.hom.app (D.tensor X Y) = D.map (e.hom.app X) (e.hom.app Y) := by
  unfold inverseIso
  rw [Functor.FullyFaithful.preimageIso, ff.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id_app, Iso.hom_inv_id_assoc]
  change D.map (e.hom.app X) (𝟙 _) ≫ D.map (𝟙 _) (e.hom.app Y) ≫ 𝟙 _ = _
  rw [Category.comp_id, D.map_comp, Category.comp_id, Category.id_comp]

/-- The quasi-inverse preserves reassociations, even in the absence of units. -/
def inverse : D.Comparison A J where
  μ := p.inverseIso e ff
  natural {X X' Y Y'} f g := by
    apply ff.map_injective
    apply (cancel_mono (e.hom.app _)).mp
    apply (cancel_epi (p.μ (J.obj X) (J.obj Y)).hom).mp
    have n {S T : H} (a : S ⟶ T) : F.map (J.map a) ≫ e.hom.app T = e.hom.app S ≫ a :=
      e.hom.naturality a
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, ← p.natural_assoc, n,
      p.inverseIso_eq_assoc, p.inverseIso_eq, D.map_comp, D.map_comp, n, n]
  assoc X Y Z := by
    apply ff.map_injective
    apply (cancel_mono (e.hom.app _)).mp
    apply (cancel_epi (p.μ (A.tensor (J.obj X) (J.obj Y)) (J.obj Z)).hom).mp
    have : IsIso (D.right (p.μ (J.obj X) (J.obj Y)).hom (F.obj (J.obj Z))) :=
      (D.tensorRight _).map_isIso _
    apply (cancel_epi (D.right (p.μ (J.obj X) (J.obj Y)).hom (F.obj (J.obj Z)))).mp
    have n {S T : H} (a : S ⟶ T) : F.map (J.map a) ≫ e.hom.app T = e.hom.app S ≫ a :=
      e.hom.naturality a
    simp only [F.map_comp, Category.assoc, ← p.natural_right_assoc, n, p.inverseIso_eq_assoc,
      p.assoc_assoc, ← p.natural_left_assoc, p.inverseIso_eq]
    rw [← Category.assoc, ← Category.assoc]
    simp only [right, left, D.map_comp, Category.id_comp, Category.comp_id,
      Category.assoc, p.inverseIso_eq]
    exact D.naturality (e.hom.app X) (e.hom.app Y) (e.hom.app Z)

end Inverse

end Comparison
end CatLib.TensorReassociation
