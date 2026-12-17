/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:36:55 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Center.Gray

/-! # Right modules and changes of scalars in an ordered Gray monoid

A right action on `x` is an arrow `x * a ⟶ x`. The unit `1 ≤ a` gives
the other inequality, so right modules are precisely the fixed points
of right multiplication by `a`. The order presentation admits a free
module adjunction, restriction and extension, and transport along
arbitrary inverse bimodules. No braiding is needed for these results.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}

/-- Fixed-point presentation of the ordered right modules. -/
abbrev Right (S : Alg P) := {x : P // x * S.obj = x}

/-- The unit of the algebra makes the action inequality an equality. -/
theorem right_fixed_iff (S : Alg P) (x : P) : x * S.obj = x ↔ x * S.obj ≤ x :=
  ⟨Eq.le, fun h => le_antisymm h ((mul_one x).symm.le.trans (mul_le_mul' le_rfl (unit_le S.alg)))⟩

/-- The free right module on `x` has carrier `x * S.obj`. -/
def freeRight (S : Alg P) (x : P) : S.Right :=
  ⟨x * S.obj, by rw [mul_assoc, idem S.alg]⟩

/-- Free right modules give a reflection. -/
theorem right_gc (S : Alg P) : GaloisConnection S.freeRight Subtype.val := by
  intro x m
  change x * S.obj ≤ m.val ↔ x ≤ m.val
  exact ⟨fun h => ((mul_one x).symm.le.trans (mul_le_mul' le_rfl (unit_le S.alg))).trans h,
    fun h => (mul_le_mul' h le_rfl).trans m.property.le⟩

/-- The free and forgetful functors are adjoint. -/
def rightAdjunction (S : Alg P) :
    S.right_gc.monotone_l.functor ⊣ S.right_gc.monotone_u.functor :=
  S.right_gc.adjunction

/-- Restrict along an algebra map, leaving the carrier unchanged. -/
def restrictRight (f : S.alg.Hom T.alg) : T.Right →o S.Right where
  toFun m := ⟨m.val, (right_fixed_iff S _).2
    ((mul_le_mul' le_rfl (leOfHom f.hom.as)).trans m.property.le)⟩
  monotone' := fun _ _ h => h

/-- Extend scalars along an algebra map by the relative product with `T`. -/
def extendRight (_f : S.alg.Hom T.alg) : S.Right →o T.Right where
  toFun m := freeRight T m.val
  monotone' := fun _ _ h => T.right_gc.monotone_l h

theorem extension_gc (f : S.alg.Hom T.alg) :
    GaloisConnection (extendRight f) (restrictRight f) :=
  fun m n => T.right_gc m.val n

/-- Extension of scalars is left adjoint to restriction. -/
def extensionAdjunction (f : S.alg.Hom T.alg) :
    (extendRight f).monotone.functor ⊣ (restrictRight f).monotone.functor :=
  (extension_gc f).adjunction

@[simp] theorem extend_restrict (f : S.alg.Hom T.alg) (n : T.Right) :
    extendRight f (restrictRight f n) = n := Subtype.ext n.property

/-- Two successive extensions of scalars agree with a single extension. -/
theorem extend_trans (f : S.alg.Hom T.alg) (g : T.alg.Hom U.alg) (h : S.alg.Hom U.alg)
    (m : S.Right) : extendRight g (extendRight f m) = extendRight h m := by
  apply Subtype.ext
  change m.val * T.obj * U.obj = m.val * U.obj
  rw [mul_assoc]
  have t : T.obj * U.obj = U.obj := le_antisymm
    ((mul_le_mul' (leOfHom g.hom.as) le_rfl).trans (idem U.alg).le)
    ((one_mul U.obj).symm.le.trans (mul_le_mul' (unit_le T.alg) le_rfl))
  rw [t]

/-- Tensor a right `T`-module with a `(T,S)`-bimodule. -/
def actRight (x : S ⟶ T) : T.Right →o S.Right where
  toFun m := ⟨m.val * x.val, by rw [mul_assoc, x.property.2]⟩
  monotone' := fun _ _ h => mul_le_mul' h le_rfl

@[simp] theorem actRight_id (m : S.Right) : actRight (𝟙 S) m = m :=
  Subtype.ext m.property

theorem actRight_comp (x : S ⟶ T) (y : T ⟶ U) (m : U.Right) :
    actRight x (actRight y m) = actRight (x ≫ y) m :=
  Subtype.ext (mul_assoc m.val y.val x.val)

/-- An inverse pair of bimodules gives an order equivalence of right
modules, contravariant in the Morita 1-cell. -/
def rightTransport (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    T.Right ≃o S.Right where
  toFun := actRight x
  invFun := actRight y
  left_inv m := by rw [actRight_comp, hy, actRight_id]
  right_inv m := by rw [actRight_comp, hx, actRight_id]
  map_rel_iff' := by
    intro m n
    refine ⟨fun h => ?_, fun h => (actRight x).monotone h⟩
    have e : actRight y (actRight x m) ≤ actRight y (actRight x n) :=
      (actRight y).monotone h
    simpa only [actRight_comp, hy, actRight_id] using e

/-- The transported module 2-categories are biequivalent. -/
def rightBiequivalence (e : Bicategory.Equivalence S T) :
    Biequivalence (LocallyDiscrete T.Right) (LocallyDiscrete S.Right) :=
  liftEquivalence (rightTransport e.hom e.inv (inverse_pair e).1 (inverse_pair e).2)

/-- The tensor unit regarded as an algebra. -/
def unitAlg (P : Type*) [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P] :
    Alg P :=
  ⟨1, algebra le_rfl (one_mul _).le⟩

/-- A right module is a bimodule with trivial left algebra. -/
def rightAsBimodule (S : Alg P) : S.Right ≃o (S ⟶ unitAlg P) where
  toFun m := ⟨m.val, one_mul _, m.property⟩
  invFun x := ⟨x.val, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The corresponding presentation of left modules. -/
def leftAsBimodule (S : Alg P) : Ordered.Module S.alg ≃o (unitAlg P ⟶ S) where
  toFun n := ⟨n.obj, fixed n, mul_one _⟩
  invFun x := leftModule (S := (unitAlg P).alg) (T := S.alg) x
  left_inv _ := module_ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end CatLib.TwoCategory.Gray.Ordered.Alg
