/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:21:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import CatLib.HopfAlgebra.FiniteAntipode
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Scalar extension of triangular and quasitriangular structures -/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorLeg Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (K : Type*) [Field K] [Algebra k K]
local notation "E" => K ⊗[k] H

def liftTwo : H ⊗[k] H →ₐ[k] E ⊗[K] E :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K k k _ _).comp
    (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeRight)

def liftThree : H ⊗[k] (H ⊗[k] H) →ₐ[k] E ⊗[K] (E ⊗[K] E) :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K k k _ _).comp
    (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (liftTwo K))

@[simp] theorem liftTwo_tmul (a b : H) :
    liftTwo K (a ⊗ₜ[k] b) = (1 ⊗ₜ[k] a) ⊗ₜ[K] (1 ⊗ₜ[k] b) := by
  simp [liftTwo]

@[simp] theorem liftThree_tmul (a : H) (t : H ⊗[k] H) :
    liftThree K (a ⊗ₜ[k] t) = (1 ⊗ₜ[k] a) ⊗ₜ[K] liftTwo K t := by
  simp [liftThree]

theorem liftTwo_comul (x : H) :
    liftTwo K (comul (R := k) x) = comul (R := K) (1 ⊗ₜ[k] x : E) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one]
  generalize comul (R := k) x = t
  induction t with
  | tmul a b => rw [liftTwo_tmul]; rfl
  | add a b ha hb => rw [map_add, ha, hb, TensorProduct.tmul_add, map_add]

theorem liftTwo_comm (t : H ⊗[k] H) :
    liftTwo K (Algebra.TensorProduct.comm k H H t) =
      Algebra.TensorProduct.comm K (E) (E) (liftTwo K t) := by
  induction t with
  | tmul a b => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

local notation "δ" => Bialgebra.comulAlgHom k H
local notation "Δ" => Bialgebra.comulAlgHom K (E)

theorem liftThree_first (t : H ⊗[k] H) :
    liftThree K (deltaFirst (δ) t) = deltaFirst (Δ) (liftTwo K t) := by
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul a b =>
    rw [liftTwo_tmul]
    change liftThree K (TensorProduct.assoc k H H H (comul a ⊗ₜ[k] b)) =
      TensorProduct.assoc K (E) (E) (E) (comul (1 ⊗ₜ[k] a) ⊗ₜ[K] (1 ⊗ₜ[k] b))
    rw [← liftTwo_comul]
    generalize comul (R := k) a = z
    induction z with
    | tmul x y => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

theorem liftThree_last (t : H ⊗[k] H) :
    liftThree K (deltaLast (δ) t) = deltaLast (Δ) (liftTwo K t) := by
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul a b => simp [deltaLast, liftTwo_comul]

theorem liftThree_outer (t : H ⊗[k] H) :
    liftThree K (outerTwo t) = outerTwo (liftTwo K t) := by
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul a b => simp [Algebra.TensorProduct.one_def]

theorem liftThree_left (t : H ⊗[k] H) :
    liftThree K (firstTwo t) = firstTwo (liftTwo K t) := by
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul a b => simp [firstTwo, Algebra.TensorProduct.one_def]

theorem liftThree_right (t : H ⊗[k] H) :
    liftThree K (lastTwo t) = lastTwo (liftTwo K t) := by
  simp [lastTwo, Algebra.TensorProduct.one_def]

variable [FiniteDimensional k H] (q : QuasitriangularStructure k H)

def baseChange : QuasitriangularStructure K (E) where
  antipode_bijective := finite_antipode_bijective K (E)
  R := Units.map (liftTwo (k := k) (H := H) K).toMonoidHom q.R
  delta_first := by
    change deltaFirst (Δ) (liftTwo K q.R.val) = outerTwo (liftTwo K q.R.val) * lastTwo (liftTwo K q.R.val)
    rw [← liftThree_first, q.delta_first, map_mul, liftThree_outer, liftThree_right]
  delta_last := by
    change deltaLast (Δ) (liftTwo K q.R.val) = outerTwo (liftTwo K q.R.val) * firstTwo (liftTwo K q.R.val)
    rw [← liftThree_last, q.delta_last, map_mul, liftThree_outer, liftThree_left]
  intertwines := by
    intro z
    change _ = liftTwo K q.R.val * comul (R := K) z * liftTwo K (q.R⁻¹).val
    induction z with
    | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]
    | tmul a x =>
      rw [show a ⊗ₜ[k] x = a • (1 ⊗ₜ[k] x : E) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, map_smul, mul_smul_comm, smul_mul_assoc, ← liftTwo_comul, ← liftTwo_comm,
        q.intertwines, map_mul, map_mul]

theorem IsTriangular.baseChange (h : q.IsTriangular) : (q.baseChange K).IsTriangular := by
  apply Units.ext
  change liftTwo K (q.R⁻¹).val = Algebra.TensorProduct.comm K (E) (E) (liftTwo K q.R.val)
  rw [← liftTwo_comm, h]
  rfl

end CatLib.QuasitriangularStructure
