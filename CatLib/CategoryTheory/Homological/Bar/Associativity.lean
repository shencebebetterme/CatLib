/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:29:17 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Bilinear

/-! # Associativity and units for the relative Yoneda product

All reindexings of degrees are explicit. Only associativity and the
zero laws for natural numbers are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]
  {m n i : ℕ} {Y : C}

/-- Transport along an equality of degrees. -/
def regrade (P : Augmented C) (Y : C) (e : m = n) :
    (P.complex k Y).homology m ≃ₗ[k] (P.complex k Y).homology n := by
  subst n
  exact LinearEquiv.refl _ _

theorem regrade_class (e : m = n) (f : P.cocycles k Y m) (g : P.cocycles k Y n)
    (h : f.val = P.castTerm e ≫ g.val) :
    regrade k P Y e (P.classOf k Y m f) = P.classOf k Y n g := by
  subst n
  have he : f = g := Subtype.ext (h.trans (id_comp _))
  subst g
  rfl

/-- The class of the augmentation is the unit. -/
def identityCycle (P : Augmented C) : P.cocycles k (P.obj 0) 0 :=
  ⟨P.d 0, P.square 0⟩

def identityClass (P : Augmented C) : (P.complex k (P.obj 0)).homology 0 :=
  P.classOf k _ 0 (identityCycle k P)

def identityLift (P : Augmented C) : P.Lifting P 0 (P.d 0) where
  map j := P.castTerm (Nat.zero_add j)
  start := id_comp _
  step j := P.d_castTerm (Nat.zero_add j)

variable {D : Type*} [Category* D] {U : C ⥤ D}
  [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {R : Augmented C} (hP : P.Resolves U) (hQ : Q.Resolves U) (hR : R.Resolves U)

theorem identity_yoneda (x : (P.complex k Y).homology n) :
    regrade k P Y (Nat.zero_add n) (yoneda k hP hP (identityClass k P) x) = x := by
  obtain ⟨f, rfl⟩ := P.classOf_surjective k Y n x
  rw [identityClass, yoneda_classOf k hP hP _ f (identityLift P)]
  exact regrade_class k _ _ _ rfl

theorem yoneda_identity (x : (P.complex k (Q.obj 0)).homology n) :
    yoneda k hP hQ x (identityClass k Q) = x := by
  obtain ⟨f, rfl⟩ := P.classOf_surjective k _ n x
  let l := hP.lifting hQ n f.val f.property
  rw [identityClass, yoneda_classOf k hP hQ f _ l]
  exact congrArg (P.classOf k _ n) (Subtype.ext l.start)

theorem yoneda_assoc (x : (P.complex k (Q.obj 0)).homology m)
    (y : (Q.complex k (R.obj 0)).homology n) (z : (R.complex k Y).homology i) :
    regrade k P Y (Nat.add_assoc m n i) (yoneda k hP hR (yoneda k hP hQ x y) z) =
      yoneda k hP hQ x (yoneda k hQ hR y z) := by
  obtain ⟨g, rfl⟩ := P.classOf_surjective k _ m x
  obtain ⟨f, rfl⟩ := Q.classOf_surjective k _ n y
  obtain ⟨a, rfl⟩ := R.classOf_surjective k _ i z
  let l := hP.lifting hQ m g.val g.property
  let r := hQ.lifting hR n f.val f.property
  rw [yoneda_classOf k hP hQ g f l, yoneda_classOf k hP hR _ a (l.comp r),
    yoneda_classOf k hQ hR f a r, yoneda_classOf k hP hQ g _ l]
  apply regrade_class
  simp only [Lifting.product, Lifting.compose, Lifting.comp, assoc]

end CatLib.Augmented
