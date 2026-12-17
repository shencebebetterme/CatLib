/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:04:42 +08:00
-/
module

public import CatLib.TensorCategory.SimpleDualPermutation

/-! # Double duality on simple objects (EGNO 4.2.10)

Take the union of all FP-dimension levels in Lemma 4.2.11. The square of the
resulting permutation describes the covariant double dual, with no choice
of an identification of an object with its double dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing
open CategoryTheory MonoidalCategory
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [RingCategory k C] [Fintype (SimpleClass C)]

/-- EGNO left duality, taken on all simple classes at once. -/
def dualPermutation : Equiv.Perm (SimpleClass C) :=
  let e : {_i : SimpleClass C // True} ≃ SimpleClass C :=
    Equiv.subtypeUnivEquiv (fun _ => trivial)
  let d := restrictDual (C := C) k (fun _ => True) (fun i _ => simple_dual_rep k i)
  (e.symm.trans d).trans e

/-- Duality on the chosen simple representatives realizes this permutation. -/
def dualRepIso (i : SimpleClass C) : (i.repᘁ : C) ≅ (dualPermutation k i).rep :=
  have := simple_dual_rep k i
  (SimpleClass.repOfIso (i.repᘁ : C)).symm

/-- The double dual realizes the square of the permutation, since duality
reverses the direction of the first comparison. -/
def doubleDualRepIso (i : SimpleClass C) :
    (doubleDual C).obj i.rep ≅ ((dualPermutation k).trans (dualPermutation k) i).rep :=
  (dualIso (dualRepIso k i)).symm ≪≫ dualRepIso k (dualPermutation k i)

end CatLib.GrothendieckRing
