/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:41:28 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Reduction


/-! # The additive structure on deformations in automorphism coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)}
  {A : CosimplicialObject GrpCat.{v}} {B : CosimplicialObject GrpCat.{w}}
  (e : GroupIso (units (extend E)) A) (b : GroupIso (units E) B)
  {I J : SimplexCategory} {m n : ℕ}

/-- Based equivalence of two exponential representatives is precisely
equality of their additive cohomology classes. -/
theorem basedAt_exp (x y : Z E (n+1)) :
    BasedAt e b (expEquiv e b _ x) (expEquiv e b _ y) ↔ cls E _ x = cls E _ y :=
  (basedAt_iff e b _ _).trans (based_iff E x y)

def classAt (a : Deformation e b (n+1)) : H E (n+1) :=
  cls E _ ((expEquiv e b _).symm a)

theorem classAt_eq (a c : Deformation e b (n+1)) :
    classAt e b a = classAt e b c ↔ BasedAt e b a c := by
  rw [classAt, classAt, ← basedAt_exp e b, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def deformationSetoid (n : ℕ) : Setoid (Deformation e b (n+1)) where
  r := BasedAt e b
  iseqv := {
    refl := fun _ => (classAt_eq e b _ _).mp rfl
    symm := fun h => (classAt_eq e b _ _).mp ((classAt_eq e b _ _).mpr h).symm
    trans := fun h g => (classAt_eq e b _ _).mp (((classAt_eq e b _ _).mpr h).trans
      ((classAt_eq e b _ _).mpr g)) }

/-- The quotient of actual automorphisms by gauges specializing to 1. -/
def DeformationSpace (n : ℕ) := Quotient (deformationSetoid e b n)

def ofDeformation (x : Deformation e b (n+1)) : DeformationSpace e b n := Quotient.mk _ x

def deformationClasses (n : ℕ) : Space E n ≃ DeformationSpace e b n :=
  Quotient.congr (deformationEquiv e b (n+1)) (fun x y => (basedAt_iff e b x y).symm)

def additiveClasses (n : ℕ) : DeformationSpace e b n ≃ H E (n+1) :=
  (deformationClasses e b n).symm.trans (spaceEquiv E n)

instance (n : ℕ) : AddCommGroup (DeformationSpace e b n) :=
  (additiveClasses e b n).addCommGroup

instance (n : ℕ) : Module R (DeformationSpace e b n) :=
  AddEquiv.module R (additiveClasses e b n).addEquiv

/-- Proposition 4 for the based relation, in the given group coordinates. -/
def deformationLinear (n : ℕ) : DeformationSpace e b n ≃ₗ[R] H E (n+1) :=
  AddEquiv.linearEquiv R (additiveClasses e b n).addEquiv

theorem deformationLinear_exp (x : Z E (n+1)) :
    deformationLinear e b n (ofDeformation e b (expEquiv e b _ x)) = cls E _ x := by
  change spaceEquiv E n ((deformationClasses e b n).symm
    (deformationClasses e b n (of E (cocycleEquiv E _ x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem deformation_add (x y : Z E (n+1)) :
    ofDeformation e b (expEquiv e b _ (x+y)) =
      ofDeformation e b (expEquiv e b _ x) + ofDeformation e b (expEquiv e b _ y) := by
  apply (deformationLinear e b n).injective
  rw [map_add (deformationLinear e b n), deformationLinear_exp, deformationLinear_exp, deformationLinear_exp, map_add]

theorem deformation_smul (r : R) (x : Z E (n+1)) :
    ofDeformation e b (expEquiv e b _ (r • x)) = r • ofDeformation e b (expEquiv e b _ x) := by
  apply (deformationLinear e b n).injective
  rw [map_smul (deformationLinear e b n), deformationLinear_exp, deformationLinear_exp, map_smul]

theorem expEquiv_add (x y : Z E n) :
    (expEquiv e b n (x+y)).val = (expEquiv e b n x).val * (expEquiv e b n y).val := by
  change e.app _ (exp E (x.val + y.val)) = _
  rw [exp_add, map_mul]
  rfl

theorem expEquiv_smul (r : R) (x : Z E n) :
    (expEquiv e b n (r • x)).val = e.app _ ((scale E r).app _ (exp E x.val)) := by
  rw [scale_exp]
  rfl

end CatLib.Cosimplicial.Tangent
