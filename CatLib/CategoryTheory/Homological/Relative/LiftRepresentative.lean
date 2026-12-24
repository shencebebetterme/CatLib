/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:57:42 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.PathClass

/-! # Lifting a specified representative through one exact sequence

A change of representative is absorbed by changing the comparison
arrow by a map through the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
local notation "pc" => precompClass (Adjunction.counit a) k

namespace RelativeExtension

variable {P : Augmented C} (r : P.Resolves U) (S : RelativeExtension U W Z)
  (m : ℕ) (x : P.cocycles k Z m) (y : P.cocycles k W (m+1))

/-- The two commuting squares of one comparison step in FGS (15). -/
def Fits : Prop :=
  ∃ b : P.obj (m+1) ⟶ S.middle, b ≫ S.q = x.val ∧ y.val ≫ S.i = P.d (m+1) ≫ b

theorem fits_iff : S.Fits k m x y ↔
    S.seq.postConnect a k r m (P.classOf k Z m x) = P.classOf k W (m+1) y := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact S.seq.postConnect_class a k r m x b hb y he
  · intro h
    obtain ⟨b, t, hb, ht, eq⟩ := S.seq.exists_postConnect a k r m x
    rw [eq, P.classOf_eq, P.boundary_succ] at h
    obtain ⟨f, hf⟩ := h
    refine ⟨b - f ≫ S.i, ?_, ?_⟩
    · rw [Preadditive.sub_comp, hb, assoc, S.seq.zero, comp_zero, sub_zero]
    · rw [Preadditive.comp_sub, ← assoc, hf, Preadditive.sub_comp, ht, sub_sub_cancel]

end RelativeExtension

namespace Augmented

variable (P : Augmented C) (W : C)

/-- Reindex only the degree, retaining the cochain. -/
def changeDegree (u : m = n) (x : P.cocycles k W m) : P.cocycles k W n := u ▸ x

theorem changeDegree_class (u : m = n) (y : P.cocycles k W m) :
    P.classOf k W n (P.changeDegree k W u y) =
      regrade k P W u (P.classOf k W m y) := by
  subst n
  rfl

theorem changeDegree_iff (u : m = n) (x : (P.complex k W).homology m) (y : P.cocycles k W n) :
    x = P.classOf k W m (P.changeDegree k W u.symm y) ↔
      regrade k P W u x = P.classOf k W n y := by
  subst n
  rfl

end Augmented

end CatLib
