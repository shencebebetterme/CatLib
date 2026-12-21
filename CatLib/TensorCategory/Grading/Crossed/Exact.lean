/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:38:37 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Realization

/-! # Biexactness of multiplication on the crossed product -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory Category MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] {D : Type (u+1)} [Category.{u} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (S : LinearData k G D)

open Functor.LaxMonoidal

def leftFormula (g h : G) (X : D) :
    S.summand h ⋙ tensorLeft ((S.summand g).obj X) ≅
      S.data.R g h ⋙ tensorLeft X ⋙ S.summand (g*h) := by
  let A : S.Part := (S.tag g).obj X
  let J : D ⥤ S.Part := S.tag h
  let K : D ⥤ S.Part := S.tag (g*h)
  have e : J ⋙ tensorLeft A = S.data.R g h ⋙ tensorLeft X ⋙ K := S.left_slice g h X
  refine NatIso.ofComponents (F := S.summand h ⋙ tensorLeft ((S.summand g).obj X))
    (G := (J ⋙ tensorLeft A) ⋙ S.singleton)
    (fun Y => Functor.Monoidal.μIso S.singleton A (J.obj Y))
    (fun {Y Z} f => μ_natural_right S.singleton A (J.map f)) ≪≫ ?_
  rw [e]
  exact Iso.refl _

def rightFormula (g h : G) (Y : D) :
    S.summand g ⋙ tensorRight ((S.summand h).obj Y) ≅
      tensorRight ((S.data.R g h).obj Y) ⋙ S.summand (g*h) := by
  let B : S.Part := (S.tag h).obj Y
  let J : D ⥤ S.Part := S.tag g
  let K : D ⥤ S.Part := S.tag (g*h)
  have e : J ⋙ tensorRight B = tensorRight ((S.data.R g h).obj Y) ⋙ K := S.right_slice g h Y
  refine NatIso.ofComponents (F := S.summand g ⋙ tensorRight ((S.summand h).obj Y))
    (G := (J ⋙ tensorRight B) ⋙ S.singleton)
    (fun X => Functor.Monoidal.μIso S.singleton (J.obj X) B)
    (fun {X Z} f => μ_natural_left S.singleton (J.map f) B) ≪≫ ?_
  rw [e]
  exact Iso.refl _

instance summand_left (g : G) : PreservesFiniteLimits (S.summand g) :=
  OrthogonalSum.insert_left (D := D) g

instance summand_right (g : G) : PreservesFiniteColimits (S.summand g) :=
  OrthogonalSum.insert_right (D := D) g

theorem exact_left [∀ X : D, PreservesFiniteLimits (tensorLeft X)]
    [∀ X : D, PreservesFiniteColimits (tensorLeft X)] (A : Mat_ S.Part) :
    PreservesFiniteLimits (tensorLeft A) ∧ PreservesFiniteColimits (tensorLeft A) := by
  have : (tensoringLeft (Mat_ S.Part)).Additive := by
    constructor
    intro X Y f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g
  apply OrthogonalSum.exact_pairs (I := G) (D := D) (tensoringLeft (Mat_ S.Part)) _ A
  intro g h X
  exact ⟨preservesFiniteLimits_of_natIso (S.leftFormula g h X).symm,
    preservesFiniteColimits_of_natIso (S.leftFormula g h X).symm⟩

theorem exact_right [∀ X : D, PreservesFiniteLimits (tensorRight X)]
    [∀ X : D, PreservesFiniteColimits (tensorRight X)] (A : Mat_ S.Part) :
    PreservesFiniteLimits (tensorRight A) ∧ PreservesFiniteColimits (tensorRight A) := by
  have : (tensoringRight (Mat_ S.Part)).Additive := by
    constructor
    intro X Y f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.whiskerLeft_add f g
  apply OrthogonalSum.exact_pairs (I := G) (D := D) (tensoringRight (Mat_ S.Part)) _ A
  intro h g Y
  exact ⟨preservesFiniteLimits_of_natIso (S.rightFormula g h Y).symm,
    preservesFiniteColimits_of_natIso (S.rightFormula g h Y).symm⟩

end CatLib.CrossedSystem.LinearData
