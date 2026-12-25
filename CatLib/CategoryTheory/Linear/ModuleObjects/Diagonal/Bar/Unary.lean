/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:09:46 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Faces
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Comparison


/-! # Coproduct, units and counit in the first two bar degrees
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial

variable (k H)

theorem commutative : CommutativeTo 1 (algebra k H) :=
  (powerComparison k H).symm.commutative (one_commutative U k)

theorem commutative_id : CommutativeTo 2 (invariants (BialgHom.id k H)) :=
  (powerIdentity k H).commutative (two_commutative k (Modules k H))

/-- Evaluate the bar units as actual tuple automorphisms. -/
def groupComparison : GroupIso (units (algebra k H)) (powerGroup U) where
  app I := ((powerComparison k H).group.app I).trans ((unitsCoordinates U k).app I)
  natural f x := ((unitsCoordinates U k).natural f _).trans
    (congrArg ((unitsCoordinates U k).app _) ((powerComparison k H).group.natural f x))

variable {k H}

theorem unary_zero (a : H) :
    (algebra k H).δ 0 (unary k H a) = binary k H (1 ⊗ₜ[k] a) := by
  rw [unary_eq, face_before (n := 1) 0 0 (le_refl _), binary_tmul, map_one, one_mul]
  rfl

theorem unary_one (a : H) :
    (algebra k H).δ 1 (unary k H a) = binary k H (comul (R := k) a) := by
  rw [← diagonal_one, ← diagonal_two]
  exact (barAct_diagonal (δ (n := 1) 1).toOrderHom a).trans (interval_total a)

theorem unary_two (a : H) :
    (algebra k H).δ 2 (unary k H a) = binary k H (a ⊗ₜ[k] 1) := by
  rw [unary_eq, face_after (n := 1) 2 0 (by decide), binary_tmul, map_one, mul_one]
  rfl

theorem unary_counit (a : H) : (algebra k H).σ 0 (unary k H a) = counit (R := k) a := by
  rw [unary_eq]
  exact degeneracy_at (n := 0) 0 a

theorem unary_product (a b : H) :
    (algebra k H).δ 0 (unary k H b) * (algebra k H).δ 2 (unary k H a) =
      binary k H (a ⊗ₜ[k] b) := by
  rw [unary_zero, unary_two]
  exact ((binary k H).map_mul _ _).symm.trans (by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl)

theorem constant_face (i : Fin 2) (a : k) :
    (algebra k H).δ i a = algebraMap k (power k H 1) a :=
  ((algebra k H).δ i).hom.commutes a

end CatLib.ModuleObjects.Diagonal.Bar
