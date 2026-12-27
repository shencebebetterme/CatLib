/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:18:42 +08:00
-/
module

public import CatLib.FusionCategory.BraidedAutAction
public import CatLib.CategoryTheory.Monoidal.SectionProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Extending tensor comparisons from a preserved section

A braided action on the source of a section compensates for the action on
its target. Monoidality of the first action forces naturality, associativity
and both unit laws of any extension of the section comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut
open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {B Z : Type*} [Category* B] [Category* Z] [MonoidalCategory Z]

/-- The trivial action on a braided fusion category. -/
def trivial (B : Type*) [Category* B] (k : Type*) [Field k]
    (C : Type*) [Category* C] [BraidedFusionCategory k C] : B ⥤ BraidedAut k C :=
  (Functor.const B).obj (𝟙_ _)

instance [MonoidalCategory B] : (trivial B k C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => λ_ (𝟙_ _)
    μIso_hom_natural_left := by intros; simp [trivial]
    μIso_hom_natural_right := by intros; simp [trivial]
    associativity := by intros; simp only [trivial, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]; monoidal
    left_unitality := by intros; simp [trivial]
    right_unitality := by intros; simp [trivial]; monoidal }

variable (T : B ⥤ Z ⥤ Z) [∀ X, (T.obj X).Monoidal]
    (J : C ⥤ Z) [J.Monoidal] (E : B ⥤ BraidedAut k C)

/-- A natural identification of the section after applying the action and
transporting in the target. -/
structure SectionIso where
  iso : ∀ X, (action E).obj X ⋙ J ⋙ T.obj X ≅ J
  monoidal : ∀ X, (iso X).hom.IsMonoidal
  natural : ∀ {X Y} (f : X ⟶ Y) U,
    (T.map f).app (J.obj (((action E).obj X).obj U)) ≫
      (T.obj Y).map (J.map (((action E).map f).app U)) ≫ (iso Y).hom.app U =
        (iso X).hom.app U

namespace SectionIso
attribute [instance] monoidal
variable {T J E} [MonoidalCategory B] [E.Monoidal] (s : SectionIso T J E)

/-- Tensorator on the section. -/
def mul (X Y : B) : J ⋙ T.obj X ⋙ T.obj Y ≅ J ⋙ T.obj (X ⊗ Y) :=
  SectionProduct.comparison J (s.iso X) (s.iso Y) (s.iso (X ⊗ Y)) (actionMul E X Y)

instance mul_monoidal (X Y : B) : (s.mul X Y).hom.IsMonoidal := by
  unfold mul
  infer_instance

/-- Unit on the section. -/
def unit : J ⋙ T.obj (𝟙_ B) ≅ J :=
  SectionProduct.unit J (s.iso (𝟙_ B)) (actionUnit E)

instance unit_monoidal : s.unit.hom.IsMonoidal := by
  unfold unit
  infer_instance


variable (v : ∀ X Y : B, T.obj X ⋙ T.obj Y ≅ T.obj (X ⊗ Y))
    (hv : ∀ X Y U, (v X Y).hom.app (J.obj U) = (s.mul X Y).hom.app U)
    (a : T.obj (𝟙_ B) ≅ 𝟭 Z)
    (ha : ∀ U, a.hom.app (J.obj U) = s.unit.hom.app U)

include s hv in
/-- Two extensions are natural on the section, including along non-loop arrows. -/
theorem mul_natural {X X' Y Y' : B} (f : X ≅ X') (g : Y ≅ Y') (U : C) :
    (T.map g.hom).app ((T.obj X).obj (J.obj U)) ≫
      (T.obj Y').map ((T.map f.hom).app (J.obj U)) ≫ (v X' Y').hom.app (J.obj U) =
        (v X Y).hom.app (J.obj U) ≫ (T.map (f.hom ⊗ₘ g.hom)).app (J.obj U) :=
  SectionProduct.comparison_natural J (s.iso X) (s.iso Y) (s.iso _) (actionMul E X Y)
    (s.iso X') (s.iso Y') (s.iso _) (actionMul E X' Y') (v X Y) (v X' Y')
    ((action E).mapIso f) ((action E).mapIso g) ((action E).mapIso (f ⊗ᵢ g))
    (T.mapIso f) (T.mapIso g) (T.mapIso (f ⊗ᵢ g)) (hv X Y) (hv X' Y')
    (actionMul_natural E f.hom g.hom) (s.natural _) (s.natural _) (s.natural _) U

include s hv in
/-- Associativity of the comparison on the section. -/
theorem mul_assoc (X Y L : B) (U : C) :
    (T.obj L).map ((v X Y).hom.app (J.obj U)) ≫
      (v (X ⊗ Y) L).hom.app (J.obj U) ≫ (T.map (α_ X Y L).hom).app (J.obj U) =
        (v Y L).hom.app ((T.obj X).obj (J.obj U)) ≫ (v X (Y ⊗ L)).hom.app (J.obj U) :=
  SectionProduct.comparison_assoc J (s.iso X) (s.iso Y) (s.iso (X ⊗ Y)) (s.iso L)
    (s.iso (Y ⊗ L)) (s.iso ((X ⊗ Y) ⊗ L)) (s.iso (X ⊗ Y ⊗ L))
    (actionMul E X Y) (actionMul E (X ⊗ Y) L) (actionMul E Y L) (actionMul E X (Y ⊗ L))
    (v X Y) (v (X ⊗ Y) L) (v Y L) (v X (Y ⊗ L))
    ((action E).mapIso (α_ X Y L)) (T.mapIso (α_ X Y L))
    (hv X Y) (hv (X ⊗ Y) L) (hv Y L) (hv X (Y ⊗ L))
    (actionMul_assoc E X Y L) (s.natural _) U

include s hv ha in
theorem mul_leftUnit (X : B) (U : C) :
    (v (𝟙_ B) X).hom.app (J.obj U) ≫ (T.map (λ_ X).hom).app (J.obj U) =
      (T.obj X).map (a.hom.app (J.obj U)) :=
  SectionProduct.comparison_leftUnit J (s.iso X) (s.iso (𝟙_ B ⊗ X)) (s.iso (𝟙_ B))
    (actionUnit E) a (actionMul E _ X) (v _ X) ((action E).mapIso (λ_ X))
    (T.mapIso (λ_ X)) ha (hv _ X) (action_leftUnit E X) (s.natural _) U

include s hv ha in
theorem mul_rightUnit (X : B) (U : C) :
    (v X (𝟙_ B)).hom.app (J.obj U) ≫ (T.map (ρ_ X).hom).app (J.obj U) =
      a.hom.app ((T.obj X).obj (J.obj U)) :=
  SectionProduct.comparison_rightUnit J (s.iso X) (s.iso (X ⊗ 𝟙_ B)) (s.iso (𝟙_ B))
    (actionUnit E) a (actionMul E X _) (v X _) ((action E).mapIso (ρ_ X))
    (T.mapIso (ρ_ X)) ha (hv X _) (action_rightUnit E X) (s.natural _) U
end SectionIso
end CatLib.BraidedAut
