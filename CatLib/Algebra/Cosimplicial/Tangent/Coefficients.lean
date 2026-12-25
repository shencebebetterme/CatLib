/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:45:03 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Units
public import Mathlib.Algebra.TrivSqZeroExt.Basic


/-! # Dual numbers with coefficients in a possibly noncommutative algebra

The extension consists of pairs (a,b) with multiplication
(a,b)(c,d) = (ac,ad+bc). The infinitesimal parameter is central.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open TrivSqZeroExt

/-- Dual numbers with coefficients in A. -/
abbrev D (A : Type*) := TrivSqZeroExt A A

variable {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]

lemma snd_product (x y : D A) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

/-- Extend an algebra map on both coordinates. -/
def onPairs (f : A →ₐ[R] B) : D A →ₐ[R] D B where
  toFun a := (f a.fst, f a.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext (map_mul f _ _)
    simp only [snd_product, snd_mk, fst_mk, map_add, map_mul]
  commutes' r := TrivSqZeroExt.ext (f.commutes r) (map_zero f)

/-- The parameter change ε ↦ rε. -/
def dilation (r : R) : D A →ₐ[R] D A where
  toFun a := (a.fst, r • a.snd)
  map_zero' := TrivSqZeroExt.ext rfl (smul_zero _)
  map_one' := TrivSqZeroExt.ext rfl (smul_zero _)
  map_add' x y := TrivSqZeroExt.ext rfl (smul_add r _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    simp only [snd_product, snd_mk, fst_mk, smul_add, smul_mul_assoc, mul_smul_comm]
  commutes' _ := TrivSqZeroExt.ext rfl (smul_zero _)

variable (R) in
/-- Extension of coefficients by dual numbers. -/
def dual : AlgCat.{u} R ⥤ AlgCat.{u} R where
  obj A := AlgCat.of R (D A)
  map f := AlgCat.ofHom (onPairs f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (E : CosimplicialObject (AlgCat.{u} R))

/-- Extension in every degree. -/
abbrev extend := E ⋙ dual R

theorem extend_map {I J : SimplexCategory} (f : I ⟶ J) (a : D (E.obj I)) :
    (extend E).map f a = (E.map f a.fst, E.map f a.snd) := rfl

theorem extend_commutative {n : ℕ} (h : CommutativeTo n E) : CommutativeTo n (extend E) := by
  intro I J f g e x y
  change D (E.obj I) at x y
  refine TrivSqZeroExt.ext (h f g e x.fst y.fst).eq ?_
  change E.map f x.fst * E.map g y.snd + E.map f x.snd * E.map g y.fst =
    E.map g y.fst * E.map f x.snd + E.map g y.snd * E.map f x.fst
  rw [(h f g e x.fst y.snd).eq, (h f g e x.snd y.fst).eq, add_comm]

/-- Apply the functor of units to an algebra comparison. -/
def unitsMap {E T : CosimplicialObject (AlgCat.{u} R)} (f : E ⟶ T) : units E ⟶ units T :=
  Functor.whiskerRight f (multiplicative R ⋙ MonCat.units)

/-- Reduction to the constant term. -/
def reduce : units (extend E) ⟶ units E :=
  unitsMap { app I := AlgCat.ofHom (fstHom R (E.obj I) (E.obj I))
             naturality := by intros; rfl }

/-- A constant deformation. -/
def lift : units E ⟶ units (extend E) :=
  unitsMap { app I := AlgCat.ofHom (inlAlgHom R (E.obj I) (E.obj I))
             naturality := by
               intro I J f
               apply AlgCat.hom_ext
               exact AlgHom.ext fun a => TrivSqZeroExt.ext rfl (map_zero (E.map f).hom).symm }

/-- The parameter change as an endomorphism of the cosimplicial group. -/
def scale (r : R) : units (extend E) ⟶ units (extend E) :=
  unitsMap { app I := AlgCat.ofHom (dilation r (A := E.obj I))
             naturality := by
               intro I J f
               apply AlgCat.hom_ext
               exact AlgHom.ext fun a => TrivSqZeroExt.ext rfl (map_smul (E.map f).hom r _).symm }

@[simp] theorem reduce_lift {I : SimplexCategory} (x : (units E).obj I) :
    (reduce E).app I ((lift E).app I x) = x := Units.ext rfl

@[simp] theorem reduce_scale {I : SimplexCategory} (x : (units (extend E)).obj I) (r : R) :
    (reduce E).app I ((scale E r).app I x) = (reduce E).app I x := Units.ext rfl

end CatLib.Cosimplicial.Tangent
