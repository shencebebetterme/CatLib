/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:53:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldUnit

/-! # The R-matrix on two commuting subalgebras

These identities transport the two hexagons to the conditions for
a normalized twist. The coproduct formulas use both maps separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "B" => H ⊗[k] H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)
open TensorLeg TensorProduct
variable {K : Type*} [Ring K] [Bialgebra k K]
  (i j : H →ₐc[k] K) (q : QuasitriangularStructure k H)
local notation "M" => Algebra.TensorProduct.map i.toAlgHom j.toAlgHom
local notation "F" => Algebra.TensorProduct.map i.toAlgHom (M)
local notation "G" => Algebra.TensorProduct.map i.toAlgHom
  (Algebra.TensorProduct.map j.toAlgHom j.toAlgHom)
local notation "δ" => Bialgebra.comulAlgHom k H
local notation "δ₀" => Bialgebra.comulAlgHom k K

theorem pair_first (t : B) :
    counitFirst ((M) t) = j (counitFirst t) := by
  induction t with
  | tmul x y =>
    change counit (R := k) (i x) • j y = j (counit (R := k) x • y)
    rw [CoalgHomClass.counit_comp_apply, map_smul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem pair_last (t : B) :
    counitLast ((M) t) = i (counitLast t) := by
  induction t with
  | tmul x y =>
    change counit (R := k) (j y) • i x = i (counit (R := k) y • x)
    rw [CoalgHomClass.counit_comp_apply, map_smul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem pair_delta_first (t : B) :
    (F) (deltaFirst (δ) t) = deltaFirst (δ₀) ((M) t) := by
  induction t with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    change (F) (TensorProduct.assoc k H H H (comul x ⊗ₜ[k] y)) =
      TensorProduct.assoc k K K K (comul (i x) ⊗ₜ[k] j y)
    rw [← CoalgHomClass.map_comp_comul_apply i]
    generalize comul (R := k) x = v
    induction v with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]

theorem pair_delta_last (t : B) :
    (G) (deltaLast (δ) t) = deltaLast (δ₀) ((M) t) := by
  induction t with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    change i x ⊗ₜ[k] TensorProduct.map j.toLinearMap j.toLinearMap (comul y) =
      i x ⊗ₜ[k] comul (j y)
    rw [← CoalgHomClass.map_comp_comul_apply j]
    rfl

theorem pair_deltaFirst_R :
    deltaFirst (δ₀) ((M) q.R.val) = outerTwo ((M) q.R.val) * lastTwo ((M) q.R.val) := by
  have u (t : B) : (F) (outerTwo t) = outerTwo ((M) t) := by
    induction t <;> simp_all [Algebra.TensorProduct.map_tmul]
  have v (t : B) : (F) (lastTwo t) = lastTwo ((M) t) := by
    change i.toAlgHom 1 ⊗ₜ[k] (M) t = (1 : K) ⊗ₜ[k] (M) t
    rw [map_one]
  rw [← pair_delta_first, q.delta_first, map_mul, u, v]

theorem pair_deltaLast_R :
    deltaLast (δ₀) ((M) q.R.val) = outerTwo ((M) q.R.val) * firstTwo ((M) q.R.val) := by
  have u (t : B) : (G) (outerTwo t) = outerTwo ((M) t) := by
    induction t <;> simp_all [Algebra.TensorProduct.map_tmul]
  have v (t : B) : (G) (firstTwo t) = firstTwo ((M) t) := by
    induction t <;> simp_all [firstTwo, Algebra.TensorProduct.map_tmul]
  rw [← pair_delta_last, q.delta_last, map_mul, u, v]

end CatLib.QuasitriangularStructure
