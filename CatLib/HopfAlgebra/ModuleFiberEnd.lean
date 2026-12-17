/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:33:20 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteTakeuchi
public import CatLib.CategoryTheory.Abelian.RegularGenerator

/-!
# The algebra of the forgetful functor (EGNO 1.9.15)

The endomorphisms of the regular left module are given by right multiplication.
The natural endomorphisms of the underlying vector space functor act instead by
left multiplication, so they recover the original algebra in its given order.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory FiniteEilenbergWatts
open scoped ModuleCat

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- The action of an element of the algebra on every underlying vector space. -/
def moduleFiberAction (a : A) : End (moduleFiber k A) := .of {
  app := fun X => ModuleCat.ofHom {
    toFun := fun x => a • (x : X)
    map_add' := fun x y => smul_add a (x : X) (y : X)
    map_smul' := fun r x => by
      change a • (algebraMap k A r • (x : X)) = algebraMap k A r • (a • (x : X))
      rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  naturality := fun X Y f => ModuleCat.hom_ext (LinearMap.ext fun (x : X) =>
    (map_smul f.hom.hom a x).symm) }

/-- Naturality at the map from the regular module taking one to `x`
recovers every component from a single vector. -/
theorem moduleFiber_end_apply (t : End (moduleFiber k A)) (X : FGModuleCat.{u} A) (x : X) :
    let a : A := (t.asHom.app (regular A)).hom (1 : A)
    (t.asHom.app X).hom x = a • x := by
  dsimp only
  have h := congrArg (fun f => ModuleCat.Hom.hom f (1 : A)) (t.asHom.naturality (element X x))
  change (t.asHom.app X).hom ((1 : A) • x) = _ at h
  rwa [one_smul] at h

/-- The endomorphism algebra of the underlying vector space functor on
finitely generated left modules. The algebra itself need not be finite dimensional. -/
def moduleFiberEndAlgEquiv : A ≃ₐ[k] End (moduleFiber k A) where
  toFun := moduleFiberAction k A
  invFun := fun t => (t.asHom.app (regular A)).hom (1 : A)
  left_inv a := mul_one a
  right_inv t := End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext
    (LinearMap.ext fun x => (moduleFiber_end_apply k A t X x).symm)))
  map_add' a b := End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext
    (LinearMap.ext fun (x : X) => add_smul a b x)))
  map_mul' a b := End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext
    (LinearMap.ext fun (x : X) => mul_smul a b x)))
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (R := k) (A := End (moduleFiber k A))]
    rfl

@[simp]
theorem moduleFiberEndAlgEquiv_apply (a : A) (X : FGModuleCat.{u} A) (x : X) :
    ((moduleFiberEndAlgEquiv k A a).asHom.app X).hom x = a • x := rfl

@[simp]
theorem moduleFiberEndAlgEquiv_symm_apply (t : End (moduleFiber k A)) :
    (moduleFiberEndAlgEquiv k A).symm t = (t.asHom.app (regular A)).hom (1 : A) := rfl

end CatLib
