/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:09:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Tensor-invertible objects acting on a module category

If X and Y are mutually inverse, the functors X · − and Y · − are mutually
quasi-inverse on every module category. A group of invertible objects therefore
permutes the isomorphism classes of simple module objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
variable {C : Type*} [Category* C] [MonoidalCategory C] (M : Type*) [Category* M] [MonoidalLeftAction C M]

/-- The action of X admits the quasi-inverse Y · − whenever XY ≅ 𝟙 and YX ≅ 𝟙. -/
def actionEquivalenceOfInverse {X Y : C} (xy : X ⊗ Y ≅ 𝟙_ C) (yx : Y ⊗ X ≅ 𝟙_ C) : M ≌ M :=
  CategoryTheory.Equivalence.mk (actionLeft M X) (actionLeft M Y)
    ((actionUnitNatIso C M).symm ≪≫ (curriedAction C M).mapIso yx.symm ≪≫ ((actionAssocNatIso C M).app Y).app X)
    ((((actionAssocNatIso C M).app X).app Y).symm ≪≫ (curriedAction C M).mapIso xy ≪≫ actionUnitNatIso C M)

/-- For a tensor-invertible X, the action functor X · − is an equivalence. -/
theorem IsTensorInvertible.isEquivalence_actionLeft {X : C} (h : IsTensorInvertible X) :
    (actionLeft M X).IsEquivalence := by
  obtain ⟨Y, ⟨xy⟩, ⟨yx⟩⟩ := h
  exact (actionEquivalenceOfInverse M xy yx).isEquivalence_functor

variable {G : Type*} [Group G] (L : G → C) (u : L 1 ≅ 𝟙_ C)
  (p : ∀ a b, L a ⊗ L b ≅ L (a*b))

include u p in
/-- The product and unit isomorphisms identify L(g⁻¹) with a two-sided inverse of L(g). -/
theorem isTensorInvertible_of_groupFamily (g : G) : IsTensorInvertible (L g) :=
  ⟨L g⁻¹, ⟨p g g⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ u⟩,
    ⟨p g⁻¹ g ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ u⟩⟩

variable [Limits.HasZeroMorphisms M]

/-- The action on simples sends [m] to [L(g) · m]. Its multiplication law is induced
by L(g) ⊗ L(h) ≅ L(gh) and the module associator. -/
@[instance_reducible] def groupFamilySimpleAction : MulAction G (SimpleClass M) := by
  let (g : G) := (isTensorInvertible_of_groupFamily L u p g).isEquivalence_actionLeft M
  let act (g : G) := SimpleClass.mapEquivalence (actionLeft M (L g))
  refine { smul := act, one_smul := fun i => ?_, mul_smul := fun g h i => ?_ }
  case refine_2 =>
    change act 1 i = i
    have iso := SimpleClass.mapRepIso (actionLeft M (L 1)) i ≪≫ (actionRight C i.rep).mapIso u ≪≫ λₗ[C] i.rep
    simpa [act] using SimpleClass.of_eq_iff.mpr ⟨iso⟩
  case refine_1 =>
    change act (g*h) i = act g (act h i)
    let e := SimpleClass.mapRepIso (actionLeft M (L (g*h))) i ≪≫
        (actionRight C i.rep).mapIso (p g h).symm ≪≫ αₗ (L g) (L h) i.rep ≪≫
        (actionLeft M (L g)).mapIso (SimpleClass.mapRepIso (actionLeft M (L h)) i).symm ≪≫
        (SimpleClass.mapRepIso (actionLeft M (L g)) (act h i)).symm
    simpa [act] using SimpleClass.of_eq_iff.mpr ⟨e⟩

/-- The class g • i is represented by the actual object L(g) · i.rep. -/
def groupFamilySimpleActionRep (g : G) (i : SimpleClass M) :
    letI := groupFamilySimpleAction M L u p
    (g • i).rep ≅ L g ⊙ₗ i.rep := by
  let := (isTensorInvertible_of_groupFamily L u p g).isEquivalence_actionLeft M
  exact SimpleClass.mapRepIso (actionLeft M (L g)) i

end CatLib
