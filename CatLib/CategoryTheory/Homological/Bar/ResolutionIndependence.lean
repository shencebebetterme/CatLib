/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:30:29 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.DegreeZero

/-! # Relative Ext is independent of the chosen resolution

Precomposition with degree-zero classes is functorial even if
different objects are resolved in different ways.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]
  (hP : P.Resolves U) (hQ : Q.Resolves U)
  {Y : C} {m n : ℕ}

variable {R : Augmented C} (hR : R.Resolves U) {i j : ℕ}

omit [U.PreservesEpimorphisms] [U.PreservesMonomorphisms] in
theorem regrade_trans (e : m = n) (e' : n = i) (x : (P.complex k Y).homology m) :
    regrade k P Y e' (regrade k P Y e x) = regrade k P Y (e.trans e') x := by
  subst m n
  rfl

theorem yoneda_regrade (x : (P.complex k (Q.obj 0)).homology m)
    (y : (Q.complex k Y).homology n) (e : n = i) :
    yoneda k hP hQ x (regrade k Q Y e y) =
      regrade k P Y (congrArg (m+·) e) (yoneda k hP hQ x y) := by
  subst i
  rfl

/-- The contravariant action on relative Ext. -/
def pull (f : P.obj 0 ⟶ Q.obj 0) (Y : C) (n : ℕ) :
    (Q.complex k Y).homology n →ₗ[k] (P.complex k Y).homology n :=
  (regrade k P Y (Nat.zero_add n)).toLinearMap.comp
    (yonedaLinear k hP hQ Y 0 n (P.zeroClass k _ f))

theorem pull_apply (f : P.obj 0 ⟶ Q.obj 0) (x : (Q.complex k Y).homology n) :
    pull k hP hQ f Y n x =
      regrade k P Y (Nat.zero_add n) (yoneda k hP hQ (P.zeroClass k _ f) x) := rfl

theorem pull_id (x : (P.complex k Y).homology n) :
    pull k hP hP (𝟙 _) Y n x = x := by
  rw [pull_apply, zeroClass_id, identity_yoneda]

theorem pull_comp (f : P.obj 0 ⟶ Q.obj 0) (g : Q.obj 0 ⟶ R.obj 0)
    (x : (R.complex k Y).homology n) :
    pull k hP hQ f Y n (pull k hQ hR g Y n x) = pull k hP hR (f ≫ g) Y n x := by
  rw [pull_apply, pull_apply, pull_apply, yoneda_regrade, ← yoneda_assoc,
    zeroClass_comp, regrade_trans, regrade_trans]

/-- The canonical comparison of the relative Ext modules obtained
from any two relative projective resolutions of isomorphic objects. -/
def resolutionEquiv (e : P.obj 0 ≅ Q.obj 0) (Y : C) (n : ℕ) :
    (Q.complex k Y).homology n ≃ₗ[k] (P.complex k Y).homology n where
  toLinearMap := pull k hP hQ e.hom Y n
  invFun := pull k hQ hP e.inv Y n
  left_inv x := by
    change pull k hQ hP e.inv Y n (pull k hP hQ e.hom Y n x) = x
    rw [pull_comp, e.inv_hom_id, pull_id]
  right_inv x := by
    change pull k hP hQ e.hom Y n (pull k hQ hP e.inv Y n x) = x
    rw [pull_comp, e.hom_inv_id, pull_id]

end CatLib.Augmented
