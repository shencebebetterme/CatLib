/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:08:14 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Homogeneous
public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Braiding of the neutral component

For `X` of degree `1`, the canonical identification `T 1 ≅ 𝟭 C` already
untwists the crossing with any object. Restricting the second argument to
degree `1` gives an ordinary braiding on the neutral fusion subcategory.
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


variable {X X' Y Y' Z : C}

/-- A neutral object `X` crosses any `Y` without changing its isomorphism class. -/
def neutralIso (hx : γ.component k C 1 X) (Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  B.withIso hx ((oneIso G C).app Y)

@[reassoc] theorem neutralIso_left (hx : γ.component k C 1 X) (hx' : γ.component k C 1 X')
    (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (B.neutralIso hx' Y).hom = (B.neutralIso hx Y).hom ≫ Y ◁ f :=
  B.withIso_left hx hx' f _

@[reassoc] theorem neutralIso_right (hx : γ.component k C 1 X) (f : Y ⟶ Y') :
    X ◁ f ≫ (B.neutralIso hx Y').hom = (B.neutralIso hx Y).hom ≫ f ▷ X :=
  B.withIso_right hx _ _ f ((oneIso G C).hom.naturality f).symm

theorem neutralIso_forward (hx : γ.component k C 1 X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (B.neutralIso hx (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (B.neutralIso hx Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (B.neutralIso hx Z).hom := by
  apply B.withIso_forward
  apply (cancel_epi (μ (act C (1 : G)) Y Z)).mp
  rw [Functor.Monoidal.μ_δ_assoc]
  change μ (act C (1 : G)) Y Z ≫ (oneIso G C).hom.app _ = _
  rw [NatTrans.IsMonoidal.tensor, Functor.LaxMonoidal.id_μ, Category.comp_id]
  rfl

/-- Reindexing the degree by `g = h` preserves the untwisted crossing. -/
theorem withIso_reindex {g h : G} (e : g = h) (hx : γ.component k C g X)
    (u : (act C h).obj Y ≅ Y) :
    B.withIso hx (eqToIso (congrArg (fun i => (act C i).obj Y) e) ≪≫ u) =
      B.withIso (g := h) (X := X) (e ▸ hx) u := by
  subst h
  simp [withIso]

theorem neutralIso_reverse (hx : γ.component k C 1 X) (hy : γ.component k C 1 Y) (Z : C) :
    (α_ X Y Z).inv ≫
      (B.neutralIso ((γ.component k C 1).prop_tensor hx hy) Z).hom ≫ (α_ Z X Y).inv =
    X ◁ (B.neutralIso hy Z).hom ≫ (α_ X Z Y).inv ≫ (B.neutralIso hx Z).hom ▷ Y := by
  let u := (oneIso G C).app Z
  let w := eqToIso (congrArg (fun i => (act C i).obj Z) (mul_one (1 : G))) ≪≫ u
  have step : (act C (1 : G)).map u.hom ≫ u.hom = (mulIso C 1 1).hom.app Z ≫ w.hom := by
    change (act C (1 : G)).map ((oneIso G C).hom.app Z) ≫ _ = _
    rw [map_oneIso, Category.assoc]
    rfl
  have q := B.withIso_reverse hx hy u u w step
  rw [show B.withIso (γ.tensor_support hx hy) w = _ from
    B.withIso_reindex (mul_one (1 : G)) (γ.tensor_support hx hy) u] at q
  exact q

/-- The neutral component `γ.Component 1` inherits an ordinary braiding. -/
@[instance_reducible] def neutralBraided : BraidedCategory (γ.Component 1) where
  braiding X Y := (γ.component k C 1).isoMk (B.neutralIso X.property Y.obj)
  braiding_naturality_right X _ _ f :=
    ObjectProperty.hom_ext _ (B.neutralIso_right X.property f.hom)
  braiding_naturality_left f Z :=
    ObjectProperty.hom_ext _ (B.neutralIso_left _ _ f.hom Z.obj)
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _ (B.neutralIso_forward X.property Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _ (B.neutralIso_reverse X.property Y.property Z.obj)

end CatLib.CrossedBraiding
