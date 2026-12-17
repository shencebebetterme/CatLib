/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:03:38 +08:00
-/
module

public import Mathlib.CategoryTheory.Generator.Indization
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Abelian.Indization
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-! # Representable points of an ind-object

An ind-object is recovered from its points over the original category.
The formulas here retain the existing mathlib implementation of Ind and
its small morphism spaces. They do not depend on a choice of presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)

variable {A A' : C} {X Y : Ind C}

/-- Evaluate an ind-object on a representable. -/
def points (A : C) (X : Ind C) :
    ((J).obj A ⟶ X) ≃ ((Ind.inclusion C).obj X).obj (op A) :=
  (Ind.inclusion.fullyFaithful.homEquiv.trans
    (Ind.yonedaCompInclusion.app A).homFromEquiv).trans yonedaEquiv

theorem points_pre (f : A' ⟶ A) (x : (J).obj A ⟶ X) :
    points A' X ((J).map f ≫ x) = ((Ind.inclusion C).obj X).map f.op (points A X x) := by
  change yonedaEquiv (Ind.yonedaCompInclusion.inv.app A' ≫ (Ind.inclusion C).map _) = _
  have eq : yoneda.map f ≫ Ind.yonedaCompInclusion.inv.app A =
      Ind.yonedaCompInclusion.inv.app A' ≫ (Ind.inclusion C).map ((J).map f) :=
    Ind.yonedaCompInclusion.inv.naturality f
  rw [Functor.map_comp, ← Category.assoc, ← eq,
    Category.assoc, ← yonedaEquiv_naturality]
  rfl

theorem points_post (x : (J).obj A ⟶ X) (f : X ⟶ Y) :
    points A Y (x ≫ f) = ((Ind.inclusion C).map f).app (op A) (points A X x) := by
  change yonedaEquiv (Ind.yonedaCompInclusion.inv.app A ≫ (Ind.inclusion C).map _) = _
  rw [Functor.map_comp, ← Category.assoc, yonedaEquiv_comp]
  rfl

/-- A morphism out of X is determined by precomposition with all its points. -/
theorem hom_ext {f g : X ⟶ Y}
    (h : ∀ (A : C) (x : (J).obj A ⟶ X), x ≫ f = x ≫ g) : f = g :=
  Ind.isSeparating_range_yoneda f g (by rintro _ ⟨A⟩; exact h A)

/-- Assemble the values on points, compatible with change of test object. -/
def desc (s : ∀ (A : C), ((J).obj A ⟶ X) → ((J).obj A ⟶ Y))
    (compat : ∀ (A B : C) (f : A ⟶ B) (x : (J).obj B ⟶ X),
      (J).map f ≫ s B x = s A ((J).map f ≫ x)) : X ⟶ Y :=
  (Ind.inclusion C).preimage {
    app A := ↾fun x => points A.unop Y (s A.unop ((points A.unop X).symm x))
    naturality := by
      intro A B f
      ext x
      obtain ⟨x,rfl⟩ := (points A.unop X).surjective x
      change points B.unop Y (s B.unop ((points B.unop X).symm
        (((Ind.inclusion C).obj X).map f (points A.unop X x)))) = _
      rw [show f = f.unop.op from rfl, ← points_pre, Equiv.symm_apply_apply, ← compat, points_pre]
      simp
  }

@[reassoc] theorem comp_desc
    (s : ∀ (A : C), ((J).obj A ⟶ X) → ((J).obj A ⟶ Y)) (compat) (x : (J).obj A ⟶ X) :
    x ≫ desc s compat = s A x := by
  apply (points A Y).injective
  rw [points_post, desc, Functor.map_preimage]
  simp

/-- Evaluation on a representable commutes with filtered colimits. -/
theorem preservesFiltered (A : C) :
    PreservesFilteredColimits (coyoneda.obj (op ((J).obj A))) := by
  let e : coyoneda.obj (op ((J).obj A)) ≅
      Ind.inclusion C ⋙ (evaluation _ _).obj (op A) :=
    NatIso.ofComponents (fun X => (points A X).toIso)
      (fun f => by ext x; exact points_post x f)
  constructor
  intro I _ _
  exact preservesColimitsOfShape_of_natIso e.symm

/-- A representable remains finitely presentable in the ind-completion. -/
theorem compact (A : C) : IsFinitelyPresentable.{0} ((J).obj A) := by
  let := preservesFiltered A
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact preservesSmallestFilteredColimits_of_preservesFilteredColimits _

end CatLib.IndTensor
