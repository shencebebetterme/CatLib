/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:36:25 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.RunPath
public import CatLib.CategoryTheory.Homological.Relative.TensorGrid

/-! # Tensor interchange for allowable extensions of arbitrary length

Move one short exact sequence at a time through the other string.
Every cell of the rectangle contributes one minus sign.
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
variable {P : Augmented C} (r : P.Resolves U)
local notation "Ext" => fun V i => HomologicalComplex.homology (P.complex k V) i
open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [MonoidalCategory D] [U.Monoidal]
open Augmented.Homogeneous
namespace ExtensionPath

/-- Tensor on the right throughout a string of extensions. -/
def right (Y : C) : {Z : C} → {n : ℕ} → ExtensionPath U W Z n →
    ExtensionPath U (W ⊗ Y) (Z ⊗ Y) n
  | _, _, .one S => .one (S.right Y)
  | _, _, .snoc S T => (right Y S).snoc (T.right Y)

/-- Tensor on the left throughout a string of extensions. -/
def left (Y : C) : {Z : C} → {n : ℕ} → ExtensionPath U W Z n →
    ExtensionPath U (Y ⊗ W) (Y ⊗ Z) n
  | _, _, .one S => .one (S.left Y)
  | _, _, .snoc S T => (left Y S).snoc (T.left Y)

theorem run_tensor_one (S : RelativeExtension U W Z) (T : ExtensionPath U X Y n)
    (x : Homogeneous k P (Z ⊗ Y)) :
    (T.left W).run a k r ((one (S.right Y)).run a k r x) =
      scale k P ((-1)^(n+1)) ((one (S.right X)).run a k r ((T.left Z).run a k r x)) := by
  induction T with
  | one T =>
    rw [pow_one]
    apply congrArg (tag k P (W ⊗ X) (n := x.1+2))
    rw [neg_one_zsmul]
    exact S.tensor_anticommute a k r T x.2
  | @snoc B Y n T E ih =>
    have e := S.tensor_anticommute a k r E x.2
    have he : (one (E.left W)).run a k r ((one (S.right Y)).run a k r x) =
        scale k P (-1) ((one (S.right B)).run a k r ((one (E.left Z)).run a k r x)) := by
      apply congrArg (tag k P (W ⊗ B) (n := x.1+2))
      rw [neg_one_zsmul]
      exact e
    rw [left, left, run_snoc, run_snoc, he, run_scale, ih, scale_scale, pow_succ' _ (n+1)]

theorem run_tensor (S : ExtensionPath U W Z m) (T : ExtensionPath U X Y n)
    (x : Homogeneous k P (Z ⊗ Y)) :
    (T.left W).run a k r ((S.right Y).run a k r x) =
      scale k P ((-1)^((m+1)*(n+1))) ((S.right X).run a k r ((T.left Z).run a k r x)) := by
  induction S with
  | one A =>
    rw [Nat.zero_add, Nat.one_mul]
    exact run_tensor_one a k r A T x
  | snoc S E ih =>
    rw [right, right, run_snoc, run_snoc, ih, run_tensor_one, run_scale, scale_scale,
      ← pow_add, ← Nat.succ_mul]

end ExtensionPath

end CatLib
