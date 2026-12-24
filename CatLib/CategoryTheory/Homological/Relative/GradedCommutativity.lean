/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:37:52 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CentralClass
public import CatLib.CategoryTheory.Homological.Relative.UnitPaths

/-! # Graded commutativity of the relative Ext of the unit

Over an arbitrary commutative ground ring, for a monoidal right adjoint
between a rigid abelian tensor category and a preadditive monoidal
category. The tensor unit can be nonsimple.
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
open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [MonoidalCategory D] [U.Monoidal]

namespace Bar

local notation "I" => 𝟙_ C

omit [MonoidalPreadditive C] [RigidCategory C] [MonoidalCategory D] [U.Monoidal] in
theorem unit_zero_commute (x : H (I) (I) 0) (y : H (I) (I) n) :
    regrade k (R (I)) (I) (Nat.zero_add n)
      (yoneda k (res (I)) (res (I)) x y) =
    yoneda k (res (I)) (res (I)) y x := by
  obtain ⟨f, rfl⟩ := zeroClass_bijective k (res (I)) (I) |>.surjective x
  change (I) ⟶ (I) at f
  let z : 𝟭 C ⟶ 𝟭 C := {
    app X := (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom
    naturality := by
      intro X Y g
      change g ≫ (λ_ Y).inv ≫ _ = (_ ≫ _ ≫ _) ≫ g
      rw [← assoc, leftUnitor_inv_naturality, assoc, whisker_exchange_assoc,
        leftUnitor_naturality, assoc, assoc] }
  have e : z.app (I) = f := by
    change (λ_ (I)).inv ≫ f ▷ (I) ≫ (λ_ (I)).hom = f
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  have q := yoneda_natural k (res (I)) (res (I)) z y
  erw [e] at q
  exact q

/-- The relative Yoneda algebra of the tensor unit is graded commutative. -/
theorem graded_commutative (x : H (I) (I) m) (y : H (I) (I) n) :
    regrade k (R (I)) (I) (Nat.add_comm m n) (yoneda k (res (I)) (res (I)) x y) =
      (-1 : ℤ)^(m*n) • yoneda k (res (I)) (res (I)) y x := by
  cases m with
  | zero =>
    rw [zero_mul, pow_zero, one_smul]
    exact unit_zero_commute a k x y
  | succ m =>
    cases n with
    | zero =>
      rw [mul_zero, pow_zero, one_smul, ← unit_zero_commute a k y x, regrade_trans]
      rfl
    | succ n => exact ExtensionPath.positive_commute a k x y

end Bar

end CatLib
