/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:27:16 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Cocycle
public import CatLib.CategoryTheory.Homological.Bar.Homotopy

/-! # Independence of representatives in the relative Yoneda product
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Lifting

variable {C : Type*} [Category* C] [Preadditive C] {P Q : Augmented C}
  (k : Type*) [CommRing k] [Linear k C] {Y : C} {m n : ℕ}
  {g : P.obj (m+1) ⟶ Q.obj 0} (l : P.Lifting Q m g)

/-- Compose a lifted cocycle with a second cocycle. -/
def product (f : Q.cocycles k Y n) : P.cocycles k Y (m+n) :=
  ⟨l.compose n f.val, l.closed n (Q.closed k Y n f)⟩

theorem product_class_right (f f' : Q.cocycles k Y n)
    (hf : Q.classOf k Y n f = Q.classOf k Y n f') :
    P.classOf k Y (m+n) (l.product k f) = P.classOf k Y (m+n) (l.product k f') := by
  apply (P.classOf_eq k Y (m+n) _ _).mpr
  have h := l.boundary n ((Q.classOf_eq k Y n f f').mp hf)
  simpa only [product, compose, Preadditive.comp_sub] using h

end Lifting

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]
  (hP : P.Resolves U) (hQ : Q.Resolves U)
  {Y : C} {m n : ℕ}

namespace Lifting

variable {g g' : P.obj (m+1) ⟶ Q.obj 0} (l : P.Lifting Q m g) (l' : P.Lifting Q m g')

include hP hQ in
theorem product_class (hg : P.Boundary m (g - g'))
    (f f' : Q.cocycles k Y n) (hf : Q.classOf k Y n f = Q.classOf k Y n f') :
    P.classOf k Y (m+n) (l.product k f) = P.classOf k Y (m+n) (l'.product k f') :=
  ((P.classOf_eq k Y (m+n) _ _).mpr
    (compose_congr hP hQ l l' hg n (Q.closed k Y n f))).trans
      (l'.product_class_right k f f' hf)

end Lifting

/-- Relative Yoneda product, first the degree `m` class, then the
degree `n` class. The choices disappear by `yoneda_classOf`. -/
def yoneda (x : (P.complex k (Q.obj 0)).homology m) (y : (Q.complex k Y).homology n) :
    (P.complex k Y).homology (m+n) :=
  let g := P.representative k (Q.obj 0) m x
  let f := Q.representative k Y n y
  let l := hP.lifting hQ m g.val (P.closed k (Q.obj 0) m g)
  P.classOf k Y (m+n) (l.product k f)

/-- Every filling of (19) computes the same product on cohomology. -/
theorem yoneda_classOf (g : P.cocycles k (Q.obj 0) m) (f : Q.cocycles k Y n)
    (l : P.Lifting Q m g.val) :
    yoneda k hP hQ (P.classOf k _ m g) (Q.classOf k Y n f) =
      P.classOf k Y (m+n) (l.product k f) := by
  apply Lifting.product_class k hP hQ
  · exact (P.classOf_eq k _ m _ g).mp (P.classOf_representative k _ m _)
  · exact Q.classOf_representative k _ n _

end CatLib.Augmented
