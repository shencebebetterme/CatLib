/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:58:07 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.LiftRepresentative
public import CatLib.CategoryTheory.Homological.Relative.YonedaLinear

/-! # The dashed-arrow diagram for the relative Yoneda isomorphism

FGS (14)–(15). At every junction the comparison factors through
the common image object. A cocycle represents the specified class
if and only if the entire ladder can be completed with that cocycle.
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
namespace ExtensionPath
variable {P : Augmented C} (r : P.Resolves U)
local notation "Coh" => fun V i => HomologicalComplex.homology (P.complex k V) i

/-- The comparison ladder starting with a cycle `x`, ending in a prescribed
cycle `y`. Each step uses one arrow into the corresponding middle object. -/
def Fills : {Z : C} → {n : ℕ} → ExtensionPath U W Z n → (m : ℕ) →
    P.cocycles k Z m → P.cocycles k W (m+(n+1)) → Prop
  | _, _, .one S, m, x, y => S.Fits k m x y
  | _, _, .snoc (X := X) (n := n) S T, m, x, y =>
    ∃ z : P.cocycles k X (m+1), T.Fits k m x z ∧
      Fills S (m+1) z (P.changeDegree k W
        ((Nat.add_assoc m 1 (n+1)).trans (congrArg (m+·) (Nat.one_add (n+1)))).symm y)

theorem fills_iff (S : ExtensionPath U W Z n) (m : ℕ) (x : P.cocycles k Z m)
    (y : P.cocycles k W (m+(n+1))) :
    S.Fills k m x y ↔ S.act a k r m (P.classOf k Z m x) = P.classOf k W (m+(n+1)) y := by
  induction S generalizing m with
  | one S => exact S.fits_iff a k r m x y
  | @snoc X Z n S T ih =>
    rw [Fills, act_snoc]
    constructor
    · rintro ⟨z, h, h'⟩
      rw [(T.fits_iff a k r m x z).mp h]
      exact (changeDegree_iff _ _ _ _ _ _).mp ((ih _ _ _).mp h')
    · intro h
      obtain ⟨z, e⟩ := P.classOf_surjective k X (m+1)
        (T.seq.postConnect a k r m (P.classOf k Z m x))
      refine ⟨z, (T.fits_iff a k r m x z).mpr e.symm, (ih _ _ _).mpr ?_⟩
      rw [e]
      exact (changeDegree_iff _ _ _ _ _ _).mpr h

/-- The comparison in degree zero starts at the augmentation of the resolution. -/
def Comparison (S : ExtensionPath U W (P.obj 0) n) (y : P.cocycles k W (n+1)) : Prop :=
  S.Fills k 0 (identityCycle k P) (P.changeDegree k W (Nat.zero_add (n+1)).symm y)

/-- FGS (15) for any relative resolution of the rightmost object. -/
theorem comparison_iff (S : ExtensionPath U W (P.obj 0) n) (y : P.cocycles k W (n+1)) :
    S.Comparison k y ↔
      regrade k P W (Nat.zero_add (n+1)) (S.act a k r 0 (identityClass k P)) =
        P.classOf k W (n+1) y := by
  rw [Comparison, fills_iff a k r, changeDegree_iff]
  rfl

/-- Every class representative occurs in (15), and every completed
diagram yields the class of that extension. -/
theorem bar_comparison_iff (S : ExtensionPath U W Z n) (y : (R Z).cocycles k W (n+1)) :
    S.Comparison k (P := R Z) y ↔ S.eta a k = (R Z).classOf k W (n+1) y := by
  erw [comparison_iff a k (res Z), act_id]

end ExtensionPath

namespace ExtensionPath

variable {P : Augmented C} (r : P.Resolves U)

/-- Agreement with the resolution-independent Yoneda isomorphism. -/
theorem comparison_iff_eta (S : ExtensionPath U W (P.obj 0) n) (y : P.cocycles k W (n+1)) :
    S.Comparison k y ↔
      resolutionEquiv k r (res (P.obj 0)) (Iso.refl _) W (n+1) (S.eta a k) =
        P.classOf k W (n+1) y := by
  rw [comparison_iff a k r, ← zeroClass_id]
  rfl

include a r in
/-- The class can always be computed on the specified relative resolution. -/
theorem exists_comparison (S : ExtensionPath U W (P.obj 0) n) :
    ∃ y : P.cocycles k W (n+1), S.Comparison k y := by
  obtain ⟨y, e⟩ := P.classOf_surjective k W (n+1)
    (resolutionEquiv k r (res (P.obj 0)) (Iso.refl _) W (n+1) (S.eta a k))
  exact ⟨y, (S.comparison_iff_eta a k r y).mpr e.symm⟩

end ExtensionPath

end CatLib
