/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:53:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.TensorCategory.Module.ModuleFunctors
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Equivariant endofunctors as a relative center

Let `L_X(m) = X ⊙ m`. A crossing `P L_X ≅ L_X P` relative to the action functor
is precisely a module functor structure on `P`. The relative hexagon gives the
associativity of the lineator. Its unit law follows by cancelling the action
of the tensor unit in the hexagon.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

namespace RelativeHalfBraiding
variable {P : M ⥤ M} (b : RelativeHalfBraiding (curriedActionMop C M) (mop P))

/-- Evaluate the crossing at `m` to obtain `P(X ⊙ m) ≅ X ⊙ P(m)`. -/
def actionIso (X : C) (m : M) : P.obj (X ⊙ₗ m) ≅ X ⊙ₗ P.obj m :=
  (b.β X).unmop.app m

@[reassoc] theorem actionIso_naturality_left {X Y : C} (f : X ⟶ Y) (m : M) :
    P.map (f ⊵ₗ m) ≫ (b.actionIso Y m).hom = (b.actionIso X m).hom ≫ f ⊵ₗ P.obj m :=
  congrArg (fun t => t.unmop.app m) (b.naturality f)

@[reassoc] theorem actionIso_naturality_right (X : C) {m n : M} (f : m ⟶ n) :
    P.map (X ⊴ₗ f) ≫ (b.actionIso X n).hom = (b.actionIso X m).hom ≫ X ⊴ₗ P.map f :=
  (b.β X).unmop.hom.naturality f

@[reassoc] theorem actionIso_assoc (X Y : C) (m : M) :
    (b.actionIso (X ⊗ Y) m).hom ≫ (αₗ X Y (P.obj m)).hom =
      P.map (αₗ X Y m).hom ≫ (b.actionIso X (Y ⊙ₗ m)).hom ≫ X ⊴ₗ (b.actionIso Y m).hom := by
  have h := congrArg (fun t => t.unmop.app m) (b.monoidal X Y)
  change P.map (αₗ X Y m).inv ≫ (b.actionIso _ m).hom =
    𝟙 _ ≫ (b.actionIso X _).hom ≫ 𝟙 _ ≫ X ⊴ₗ (b.actionIso Y m).hom ≫ 𝟙 _ ≫ (αₗ X Y _).inv at h
  simpa using P.map (αₗ X Y m).hom ≫= h =≫ (αₗ X Y (P.obj m)).hom

theorem actionIso_unit (m : M) :
    (b.actionIso (𝟙_ C) m).hom ≫ (λₗ[C] (P.obj m)).hom = P.map (λₗ[C] m).hom := by
  have h (X : C) := b.actionIso_naturality_left (ρ_ X).hom m
  simp only [rightUnitor_actionHom, P.map_comp, Category.assoc,
    b.actionIso_naturality_right, b.actionIso_assoc_assoc] at h
  have w := (cancel_epi (b.actionIso (𝟙_ C) ((𝟙_ C) ⊙ₗ m)).hom).mp
    ((cancel_epi (P.map (αₗ (𝟙_ C) (𝟙_ C) m).hom)).mp (h (𝟙_ C)))
  rw [← actionHomRight_comp] at w
  simpa only [unit_actionHomRight, cancel_epi, cancel_mono] using w.symm

/-- The equivariant endofunctor has lineator `X ⊙ P(m) → P(X ⊙ m)`
given by the inverse crossing. -/
def moduleFunctor : ModuleFunctor C M M where
  toFunctor := P
  linear := {
    μₗ X m := (b.actionIso X m).inv
    δₗ X m := (b.actionIso X m).hom
    δₗ_naturality_left := b.actionIso_naturality_left
    δₗ_naturality_right := b.actionIso_naturality_right
    δₗ_associativity := b.actionIso_assoc
    δₗ_unitality_inv := fun m => by
      simpa using P.map (λₗ[C] m).inv ≫= (b.actionIso_unit m).symm =≫ (λₗ[C] (P.obj m)).inv
    μₗ_naturality_left := fun {X Y} f m => by
      simpa using (b.actionIso X m).inv ≫= (b.actionIso_naturality_left f m).symm =≫ (b.actionIso Y m).inv
    μₗ_naturality_right := fun X {m n} f => (b.β X).unmop.inv.naturality f
    μₗ_associativity := fun X Y m => by
      apply (cancel_epi (b.actionIso (X ⊗ Y) m).hom).mp
      simp only [Iso.hom_inv_id_assoc, b.actionIso_assoc_assoc,
        ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id, Category.id_comp, Category.comp_id]
    μₗ_unitality := fun m => by simpa using (b.actionIso (𝟙_ C) m).inv ≫= b.actionIso_unit m
    μₗ_comp_δₗ X m := (b.actionIso X m).inv_hom_id
    δₗ_comp_μₗ X m := (b.actionIso X m).hom_inv_id }

end RelativeHalfBraiding

namespace ModuleFunctor
variable (C M)

/-- In the composition category of endofunctors, a module functor has the
relative half-braiding `P L_X ≅ L_X P` given by its oplax lineator. -/
def actionCrossing (P : ModuleFunctor C M M) :
    RelativeHalfBraiding (curriedActionMop C M) (mop P.toFunctor) where
  β X := (NatIso.ofComponents (fun m => (μₗIso P.toFunctor X m).symm)
    (fun f => δₗ_naturality_right P.toFunctor X f)).mop
  naturality f := by
    apply Quiver.Hom.unmop_inj
    ext m
    exact δₗ_naturality_left P.toFunctor f m
  monoidal X Y := by
    apply Quiver.Hom.unmop_inj
    ext m
    change P.toFunctor.map (αₗ X Y m).inv ≫ δₗ P.toFunctor _ m =
      𝟙 _ ≫ δₗ P.toFunctor X _ ≫ 𝟙 _ ≫ X ⊴ₗ δₗ P.toFunctor Y m ≫ 𝟙 _ ≫ (αₗ X Y _).inv
    simpa only [Category.id_comp] using (δₗ_associativity_inv P.toFunctor X Y m).symm

/-- Module natural transformations are precisely the maps intertwining
the crossings `P L_X ≅ L_X P` and `Q L_X ≅ L_X Q`. -/
def toActionCenter : (ModuleFunctor C M M)ᴹᵒᵖ ⥤ RelativeCenter (curriedActionMop C M) where
  obj P := ⟨mop P.unmop.toFunctor, actionCrossing C M P.unmop⟩
  map {P Q} f := ⟨f.unmop.hom.mop, fun X => by
    apply Quiver.Hom.unmop_inj
    ext m
    change f.unmop.hom.app _ ≫ δₗ Q.unmop.toFunctor X m =
      δₗ P.unmop.toFunctor X m ≫ X ⊴ₗ f.unmop.hom.app m
    apply (cancel_epi (μₗ P.unmop.toFunctor X m)).mp
    rw [μₗ_comp_δₗ_assoc, ← Category.assoc, f.unmop.comm, Category.assoc, μₗ_comp_δₗ, Category.comp_id]⟩

instance : (toActionCenter C M).Faithful where
  map_injective h := Quiver.Hom.unmop_inj (Hom.ext (congrArg (fun t => t.f.unmop) h))

/-- A map of action crossings gives the same natural transformation as a
module map, since the lax and oplax lineators are inverse. -/
def liftActionMap {P Q : ModuleFunctor C M M}
    (f : (toActionCenter C M).obj (mop P) ⟶ (toActionCenter C M).obj (mop Q)) : P ⟶ Q :=
  ⟨f.f.unmop, fun X m => by
    have h := congrArg (fun t => t.unmop.app m) (f.comm X)
    change f.f.unmop.app _ ≫ δₗ Q.toFunctor X m =
      δₗ P.toFunctor X m ≫ X ⊴ₗ f.f.unmop.app m at h
    apply (cancel_mono (δₗ Q.toFunctor X m)).mp
    rw [Category.assoc, h, μₗ_comp_δₗ_assoc, Category.assoc, μₗ_comp_δₗ, Category.comp_id]⟩

instance : (toActionCenter C M).Full where
  map_surjective f := ⟨(liftActionMap C M f).mop, rfl⟩

/-- Every relative crossing recovers its equivariant endofunctor on the
same carrier, so `Fun_C(M,M) ≃ Z_L(End(M))`. -/
instance : (toActionCenter C M).IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := ⟨fun P => ⟨mop P.2.moduleFunctor, ⟨RelativeCenter.isoMk (Iso.refl _) fun X => by
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unmop_inj
    ext m
    rfl⟩⟩⟩

/-- Composition corresponds to tensoring crossings. On carriers both
comparisons are identities, with `(P ⊗ Q)(m) = P(Q(m))`. -/
instance : (toActionCenter C M).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := RelativeCenter.isoMk (Iso.refl _) fun X => by
    apply Quiver.Hom.unmop_inj
    ext m
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ X ⊴ₗ 𝟙 _
    simp
  μIso P Q := RelativeCenter.isoMk (Iso.refl _) fun X => by
    apply Quiver.Hom.unmop_inj
    ext m
    change 𝟙 _ ≫ (P.unmop.toFunctor.map (δₗ Q.unmop.toFunctor X m) ≫ δₗ P.unmop.toFunctor X _) =
      (𝟙 _ ≫ P.unmop.toFunctor.map (δₗ Q.unmop.toFunctor X m) ≫ 𝟙 _ ≫ δₗ P.unmop.toFunctor X _ ≫ 𝟙 _) ≫ X ⊴ₗ 𝟙 _
    simp
  μIso_hom_natural_left := by intro P Q f R; apply RelativeCenter.Hom.ext; change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl
  μIso_hom_natural_right := by intro P Q R f; apply RelativeCenter.Hom.ext; change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl
  associativity := by
    intro P Q R
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    ext m
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ P.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  left_unitality := by
    intro P
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    ext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  right_unitality := by
    intro P
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    ext m
    change 𝟙 _ = P.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp }

end ModuleFunctor
end CatLib
