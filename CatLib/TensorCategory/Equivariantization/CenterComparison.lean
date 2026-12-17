/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:46:18 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CenterAction
public import CatLib.TensorCategory.Equivariantization.Induction

/-! # Equivariant central objects in the center of an equivariantization

An equivariant half-braiding in the original category crosses any equivariant
object. For finite groups, testing central morphisms on induced objects
recovers the half-braiding square at every original object.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory MonoidalCategory CategoricalGroupAction FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]

/-- Forget the half-braiding while retaining the equivariant maps on its carrier. -/
def carrier (Z : EquivariantObject G (Center C)) : EquivariantObject G C where
  obj := Z.obj.1
  u g := (Center.forget C).mapIso (Z.u g)
  mul g h := congrArg Center.Hom.f (Z.mul g h)

/-- The half-braiding is equivariant when tested against an equivariant object. -/
def crossing (Z : EquivariantObject G (Center C)) (Y : EquivariantObject G C) :
    carrier Z ⊗ Y ≅ Y ⊗ carrier Z :=
  isoMk (Z.obj.2.β Y.obj) fun g => by
    let F := act C g
    let u := (Z.u g).hom.f
    let v := (Y.u g).hom
    change (δ F _ _ ≫ (u ⊗ₘ v)) ≫ (Z.obj.2.β Y.obj).hom =
      F.map (Z.obj.2.β Y.obj).hom ≫ δ F _ _ ≫ (v ⊗ₘ u)
    apply (cancel_epi (μ F _ _)).mp
    simp only [Category.assoc, μ_δ_assoc]
    have comm := (Z.u g).hom.comm (F.obj Y.obj)
    change u ▷ F.obj Y.obj ≫ (Z.obj.2.β (F.obj Y.obj)).hom =
      (((mapEquivalence F).obj Z.obj).2.β (F.obj Y.obj)).hom ≫ F.obj Y.obj ◁ u at comm
    rw [mapEquivalence_crossing] at comm
    rw [tensorHom_def u v, Category.assoc, Z.obj.2.naturality v, ← Category.assoc, comm]
    simp only [Category.assoc]
    rw [tensorHom_def' v u]

/-- Restrict an equivariant central object's crossing to equivariant test objects. -/
def central (Z : EquivariantObject G (Center C)) : Center (EquivariantObject G C) :=
  ⟨carrier Z, {
    β := crossing Z
    naturality := fun f => Hom.ext (by
      change (𝟙 _ ⊗ₘ f.hom) ≫ _ = _ ≫ (f.hom ⊗ₘ 𝟙 _)
      erw [id_tensorHom, tensorHom_id]
      exact Z.obj.2.naturality f.hom)
    monoidal := fun X Y => Hom.ext (by
      change (Z.obj.2.β (X.obj ⊗ Y.obj)).hom = (α_ _ _ _).inv ≫
        ((Z.obj.2.β X.obj).hom ⊗ₘ 𝟙 Y.obj) ≫ (α_ _ _ _).hom ≫
        (𝟙 X.obj ⊗ₘ (Z.obj.2.β Y.obj).hom) ≫ (α_ _ _ _).inv
      rw [tensorHom_id, id_tensorHom]
      exact Z.obj.2.monoidal X.obj Y.obj) }⟩

variable (G C) in
/-- The canonical braided comparison from equivariant central objects to the center
of the equivariantization. -/
def comparison : EquivariantObject G (Center C) ⥤ Center (EquivariantObject G C) where
  obj := central
  map {X Y} f := ⟨⟨f.hom.f, fun g => congrArg Center.Hom.f (f.comm g)⟩, fun V => Hom.ext (by
    change (f.hom.f ⊗ₘ 𝟙 V.obj) ≫ _ = _ ≫ (𝟙 V.obj ⊗ₘ f.hom.f)
    erw [tensorHom_id, id_tensorHom]
    exact f.hom.comm V.obj)⟩

instance : (comparison G C).Faithful where
  map_injective e := Hom.ext (Center.ext _ _ (congrArg (fun f => f.f.hom) e))

/-- Test on the induced object of an arbitrary test object, and then on its identity
summand. This recovers the original central morphism. -/
instance [Finite G] [Abelian C] : (comparison G C).Full where
  map_surjective {Z W} f := by
    have comm (Y : EquivariantObject G C) :
        f.f.hom ▷ Y.obj ≫ (W.obj.2.β Y.obj).hom =
          (Z.obj.2.β Y.obj).hom ≫ Y.obj ◁ f.f.hom := by
      have eq := congrArg Hom.hom (f.comm Y)
      change (f.f.hom ⊗ₘ 𝟙 Y.obj) ≫ _ = _ ≫ (𝟙 Y.obj ⊗ₘ f.f.hom) at eq
      erw [tensorHom_id, id_tensorHom] at eq
      exact eq
    refine ⟨⟨⟨f.f.hom, fun X => ?_⟩, fun g => Center.ext _ _ (f.f.comm g)⟩, rfl⟩
    let Y := (induction G C).obj X
    let p := inductionπ G X
    let : IsSplitEpi p := ⟨⟨inductionι G X, inductionι_π G X⟩⟩
    have : Epi (Z.obj.1 ◁ p) := inferInstanceAs (Epi ((tensorLeft Z.obj.1).map p))
    apply (cancel_epi (Z.obj.1 ◁ p)).mp
    erw [whisker_exchange_assoc f.f.hom p, W.obj.2.naturality, ← Category.assoc,
      comm Y, Category.assoc, Z.obj.2.naturality_assoc, whisker_exchange]

end CatLib.EquivariantObject.CenterAction
