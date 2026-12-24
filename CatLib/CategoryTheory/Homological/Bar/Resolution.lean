/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:51:56 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Exact

/-! # Relative projective resolutions and relative Ext

Following Faitg–Gainutdinov–Schweigert, Definition 2.2, the
augmentation object is in slot zero and the cochains start at slot
one. The bar complex for a resolvent pair is the special case in
which all the terms are iterated applications of the comonad.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace CatLib
open CategoryTheory Category Limits
variable {C D : Type*} [Category* C] [Category* D]

/-- An augmented complex resolves its object in slot zero. -/
structure Augmented (C : Type*) [Category* C] [Preadditive C] where
  obj : ℕ → C
  d (n : ℕ) : obj (n+1) ⟶ obj n
  square (n : ℕ) : d (n+1) ≫ d n = 0

namespace Augmented
variable [Preadditive C] (P : Augmented C) (k : Type*) [CommRing k] [Linear k C] (Y : C)

abbrev cochains (n : ℕ) := ModuleCat.of k (P.obj (n+1) ⟶ Y)

def differential (n : ℕ) : P.cochains k Y n ⟶ P.cochains k Y (n+1) :=
  ModuleCat.ofHom (Linear.leftComp k Y (P.d (n+1)))

theorem differential_sq (n : ℕ) :
    P.differential k Y n ≫ P.differential k Y (n+1) = 0 := by
  ext f
  change P.d (n+2) ≫ P.d (n+1) ≫ f = 0
  rw [← assoc, P.square, zero_comp]

/-- Apply `Hom(−,Y)` to the unaugmented part. -/
abbrev complex := CochainComplex.of (P.cochains k Y) (P.differential k Y)
  (P.differential_sq k Y)

end Augmented

section
variable [Abelian C]

/-- The conditions of a relatively projective resolution of `P.obj 0`. -/
structure Augmented.Resolves (P : Augmented C) (U : C ⥤ D) : Prop where
  projective (n : ℕ) : IsProjectiveRelativeTo U (P.obj (n+1))
  allowable (n : ℕ) : Allowable U (P.d n)
  epi : Epi (P.d 0)
  exact (n : ℕ) : (ShortComplex.mk _ _ (P.square n)).Exact

variable (P : Augmented C) {U : C ⥤ D}

/-- The relative Ext group evaluated by this projective resolution. -/
abbrev Augmented.relativeExt (_ : P.Resolves U)
    (k : Type*) [CommRing k] [Linear k C] (Y : C) (n : ℕ) :=
  (P.complex k Y).homology n

end
end CatLib

namespace CatLib.Bar
open CategoryTheory Category Limits

variable {C : Type*} [Category* C]

section
variable [Preadditive C] {G : C ⥤ C} (ε : G ⟶ 𝟭 C) (X : C)

/-- The bar resolution augmented by the counit. -/
def augmented : Augmented C where
  obj n := term G n X
  d n := d ε n X
  square n := d_comp_d ε n X

variable (k : Type*) [CommRing k] [Linear k C]

/-- The complex computing comonad cohomology with contravariant
representable coefficients, GHS Definition 2.9. -/
abbrev complex (Y : C) := (augmented ε X).complex k Y

end

variable {D : Type*} [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful] (a : L ⊣ U) (X : C)

theorem resolution : (augmented a.counit X).Resolves U where
  projective n := projective_term a n X
  allowable n := allowable a n X
  epi := (adjunctionSplitting a).epi X
  exact n := (adjunctionSplitting a).exact n X

/-- The relative Ext group for the adjunction evaluated using its
canonical bar resolution. -/
abbrev relativeExt (k : Type*) [CommRing k] [Linear k C] (Y : C) (n : ℕ) :=
  (augmented a.counit X).relativeExt (resolution a X) k Y n

end CatLib.Bar
