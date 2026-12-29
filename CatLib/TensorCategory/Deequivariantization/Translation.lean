/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:21:51 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Translation of maps between underlying objects

For `X,Y ∈ Cᴳ`, the action on `Hom_C(U X, U Y)` transports `T g f` by the
two equivariant structures. Its fixed points are precisely the equivariant
arrows. This action respects composition and the tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

/-- Conjugate `T g f` by the structure isomorphisms `u g` on source and target. -/
def translate (g : G) (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) : X.obj ⟶ Y.obj :=
  (X.u g).inv ≫ (act C g).map f ≫ (Y.u g).hom

@[simp] theorem translate_hom (g : G) {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    translate g X Y f.hom = f.hom := by
  rw [translate, ← f.comm, Iso.inv_hom_id_assoc]

@[simp] theorem translate_id (g : G) (X : EquivariantObject G C) :
    translate g X X (𝟙 X.obj) = 𝟙 X.obj :=
  translate_hom g (𝟙 X)

theorem translate_comp (g : G) (X Y Z : EquivariantObject G C)
    (f : X.obj ⟶ Y.obj) (p : Y.obj ⟶ Z.obj) :
    translate g X Z (f ≫ p) = translate g X Y f ≫ translate g Y Z p := by
  simp only [translate, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

@[simp] theorem translate_one (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) :
    translate 1 X Y f = f := by
  apply (cancel_epi (X.u 1).hom).mp
  rw [translate, Iso.hom_inv_id_assoc, u_one, u_one]
  exact (oneIso G C).hom.naturality f

theorem translate_mul (g h : G) (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) :
    translate (g*h) X Y f = translate g X Y (translate h X Y f) := by
  apply (cancel_epi ((act C g).map (X.u h).hom ≫ (X.u g).hom)).mp
  conv_lhs => rw [X.mul, Category.assoc, translate, Iso.hom_inv_id_assoc]
  conv_rhs => rw [Category.assoc, translate, Iso.hom_inv_id_assoc, translate, ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc, Y.mul]
  exact ((mulIso C g h).hom.naturality_assoc f _).symm

/-- The equivariance square for `f` is exactly invariance under translation. -/
theorem invariant_iff (g : G) (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) :
    translate g X Y f = f ↔ (X.u g).hom ≫ f = (act C g).map f ≫ (Y.u g).hom := by
  rw [← cancel_epi (X.u g).hom, translate, Iso.hom_inv_id_assoc, eq_comm]

theorem translate_surjective (g : G) (X Y : EquivariantObject G C) :
    Function.Surjective (translate g X Y) := by
  intro f
  refine ⟨(act C g).preimage ((X.u g).hom ≫ f ≫ (Y.u g).inv), ?_⟩
  rw [translate, Functor.map_preimage]
  simp

variable [MonoidalCategory C] [MonoidalGroupAction G C]

/-- The diagonal action on tensor products gives `g(f ⊗ p) = g(f) ⊗ g(p)`. -/
theorem translate_tensor (g : G) (X Y Z W : EquivariantObject G C)
    (f : X.obj ⟶ Y.obj) (p : Z.obj ⟶ W.obj) :
    translate g (X ⊗ Z) (Y ⊗ W) (f ⊗ₘ p) = translate g X Y f ⊗ₘ translate g Z W p := by
  apply (cancel_epi ((X ⊗ Z).u g).hom).mp
  rw [translate, Iso.hom_inv_id_assoc]
  change (act C g).map (f ⊗ₘ p) ≫ Functor.OplaxMonoidal.δ (act C g) _ _ ≫
      ((Y.u g).hom ⊗ₘ (W.u g).hom) =
    (Functor.OplaxMonoidal.δ (act C g) _ _ ≫ ((X.u g).hom ⊗ₘ (Z.u g).hom)) ≫ _
  rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, translate, translate,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

theorem translate_left (g : G) (X Y Z : EquivariantObject G C) (f : Y.obj ⟶ Z.obj) :
    translate g (X ⊗ Y) (X ⊗ Z) (X.obj ◁ f) = X.obj ◁ translate g Y Z f := by
  rw [← id_tensorHom, translate_tensor, translate_id, id_tensorHom]

theorem translate_right (g : G) (X Y Z : EquivariantObject G C) (f : X.obj ⟶ Y.obj) :
    translate g (X ⊗ Z) (Y ⊗ Z) (f ▷ Z.obj) = translate g X Y f ▷ Z.obj := by
  rw [← tensorHom_id, translate_tensor, translate_id, tensorHom_id]

end CatLib.EquivariantObject
