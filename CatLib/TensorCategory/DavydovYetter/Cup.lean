/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:38:56 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CommutativeCohomology
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The cup sign and the Yoneda sign

The parity of `(m-1)(n-1)` is that of `(m+1)(n+1)`. Using the latter
avoids truncated subtraction when either cochain has degree zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F)

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

/-- The cup convention recalled after FGS Theorem 4.12. -/
def cochainCup : term k (J) (J) m →ₗ[k] term k (J) (J) n →ₗ[k] term k (J) (J) (m+n) :=
  (-1 : ℤ)^(m+n+1) • cochainProduct k p (J) (J) (J) m n

theorem cochainCup_apply (g : term k (J) (J) m) (f : term k (J) (J) n) :
    (cochainCup k p m n g f).val =
      (-1 : ℤ)^((m+1)*(n+1)) • reindex (Nat.add_comm n m) (concat f.val g.val) := by
  change (-1 : ℤ)^(m+n+1) • (cochainProduct k p (J) (J) (J) m n g f).val = _
  rw [cochainProduct_apply, signedConcat, smul_smul, ← pow_add,
    show m+n+1 + n*m = (m+1)*(n+1) by ring]

def cupCycle (g : cycles k p (J) (J) m) (f : cycles k p (J) (J) n) :
    cycles k p (J) (J) (m+n) :=
  (-1 : ℤ)^(m+n+1) • productCycle k p (J) (J) (J) m n g f

theorem cupCycle_val (g : cycles k p (J) (J) m) (f : cycles k p (J) (J) n) :
    (cupCycle k p m n g f).val = cochainCup k p m n g.val f.val := by
  change (-1 : ℤ)^(m+n+1) • (productCycle k p (J) (J) (J) m n g f).val = _
  rw [← cochainProduct_cycle]
  rfl

def cup : H (J) (J) m →ₗ[k] H (J) (J) n →ₗ[k] H (J) (J) (m+n) :=
  (-1 : ℤ)^(m+n+1) • yoneda k p (J) (J) (J) m n

theorem cup_classOf (g : cycles k p (J) (J) m) (f : cycles k p (J) (J) n) :
    cup k p m n (classOf k p (J) (J) m g) (classOf k p (J) (J) n f) =
      classOf k p (J) (J) (m+n) (cupCycle k p m n g f) := by
  rw [cup, LinearMap.smul_apply, LinearMap.smul_apply, yoneda_classOf, cupCycle, map_zsmul]

theorem cup_commutative (x : H (J) (J) m) (y : H (J) (J) n) :
    regradeClass k p (J) (J) (Nat.add_comm m n) (cup k p m n x y) =
      (-1 : ℤ)^(m*n) • cup k p n m y x := by
  rw [cup, cup, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_zsmul, graded_commutative, smul_comm, Nat.add_comm m n]

end CatLib.DavydovYetter.Bar
