/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:12:17 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Extension

/-! # Gauging a crossed braiding

Equivariance makes the extended map `B.exchange X.obj Y` into a morphism of
equivariant objects. The two homogeneous crossed hexagons therefore give
a braiding on the existing equivariantization. It is a named construction
since different crossed braidings can use the same tensor action.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CatLib.CrossedBraiding
open CategoricalGroupAction

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  {γ : FusionGrading k C G} (B : CrossedBraiding γ)

open Functor.Monoidal

/-- The crossing `X.obj ⊗ Y.obj ≅ Y.obj ⊗ X.obj` intertwines the tensor
equivariance maps for every `g : G`. -/
theorem exchange_equivariant (X Y : EquivariantObject G C) (g : G) :
    ((X ⊗ Y).u g).hom ≫ (B.exchange X.obj Y).hom =
      (act C g).map (B.exchange X.obj Y).hom ≫ ((Y ⊗ X).u g).hom := by
  let F := act C g
  change (δ F X.obj Y.obj ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ≫ _ =
    F.map _ ≫ δ F Y.obj X.obj ≫ ((Y.u g).hom ⊗ₘ (X.u g).hom)
  apply (cancel_epi (μ F X.obj Y.obj)).mp
  rw [Category.assoc, μ_δ_assoc, tensorHom_def', Category.assoc, B.exchange_left,
    tensorHom_def, ← Category.assoc (δ F Y.obj X.obj),
    ← Category.assoc (F.map _), ← Category.assoc (μ F X.obj Y.obj), B.exchange_translate X.obj Y g]
  simp only [Category.assoc]
  rfl

/-- The equivariant braiding has component `c X Y ≫ (Y.u g).hom ▷ X`
on the homogeneous summands of degree `g`. -/
def gaugedIso (X Y : EquivariantObject G C) : X ⊗ Y ≅ Y ⊗ X :=
  EquivariantObject.isoMk (B.exchange X.obj Y) (B.exchange_equivariant X Y)

set_option backward.isDefEq.respectTransparency false in
/-- The braiding on the equivariantization `EquivariantObject G C` obtained
by gauging `B`. -/
@[instance_reducible] def gauging : BraidedCategory (EquivariantObject G C) where
  braiding := B.gaugedIso
  braiding_naturality_right X _ _ f := by
    apply EquivariantObject.Hom.ext
    have q := B.exchange_right X.obj f
    simp only [← id_tensorHom, ← tensorHom_id] at q
    exact q
  braiding_naturality_left f Z := by
    apply EquivariantObject.Hom.ext
    have q := B.exchange_left f.hom Z
    simp only [← id_tensorHom, ← tensorHom_id] at q
    exact q
  hexagon_forward X Y Z := by
    apply EquivariantObject.Hom.ext
    have q := B.exchange_forward X.obj Y Z
    simp only [← id_tensorHom, ← tensorHom_id] at q
    exact q
  hexagon_reverse X Y Z := by
    apply EquivariantObject.Hom.ext
    have q := B.exchange_reverse X.obj Y.obj Z
    simp only [← id_tensorHom, ← tensorHom_id] at q
    exact q

/-- Forgetting the gauged crossing is exactly the extended crossed braiding. -/
theorem gauging_hom (X Y : EquivariantObject G C) :
    letI := B.gauging
    (β_ X Y).hom.hom = (B.exchange X.obj Y).hom := rfl

end CatLib.CrossedBraiding
