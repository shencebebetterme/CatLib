/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:08:09 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.YonedaEquiv

/-! # A resolution-free zero test for a relative Yoneda extension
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

/-- The split extension, allowable for every functor. -/
def RelativeExtension.biprod (U : C ⥤ D) (W Z : C) : RelativeExtension U W Z :=
  ⟨W ⊞ Z, Limits.biprod.inl, Limits.biprod.snd, by simp,
    (ShortComplex.Splitting.ofHasBinaryBiproduct W Z).shortExact, by infer_instance⟩

namespace ExtensionPath
open scoped ZeroObject

/-- The split short exact sequence in length one. In longer lengths
all the interior images are zero. -/
def nullPath (U : C ⥤ D) (W : C) : (Z : C) → (n : ℕ) → ExtensionPath U W Z n
  | Z, 0 => .one (.biprod U W Z)
  | Z, n+1 => .snoc (nullPath U W 0 n) (.biprod U 0 Z)

theorem eta_null (W Z : C) (n : ℕ) :
    (nullPath U W Z n).eta a k = 0 := by
  have h (Y : C) : (RelativeExtension.biprod U Y Z).eta a k = 0 :=
    ((RelativeExtension.biprod U Y Z).seq.extensionClass_eq_zero a k).mpr
      (inferInstanceAs (IsSplitEpi (biprod.snd : Y ⊞ Z ⟶ Z)))
  cases n with
  | zero => exact h W
  | succ n =>
    rw [nullPath, eta, h]
    change regrade k (R Z) W _ ((yonedaLinear k (res Z) (res 0) W 1 (n+1)) 0 _) = _
    rw [map_zero, LinearMap.zero_apply, map_zero]

/-- FGS (14) with the zero element given by a concrete split string. -/
theorem eta_zero_iff (S : ExtensionPath U W Z n) :
    S.eta a k = 0 ↔ Relation.EqvGen Step S (nullPath U W Z n) := by
  rw [← eta_eq_iff a k, eta_null]

end ExtensionPath

end CatLib
