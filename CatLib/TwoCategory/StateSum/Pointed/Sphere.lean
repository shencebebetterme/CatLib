/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:00:54 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Pachner

/-! # The 4-sphere as the boundary of the standard 5-simplex

Every flat field is uniquely obtained from five group elements.
The product of the six oriented 10j symbols is identically one,
so the partition function is the reciprocal of the group order.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {G : Type*} [Group G]

def sphere : Chain (Fin 6) := cluster id true Finset.univ

namespace Sphere

def potential (a : Fin 5 → G) : Fin 6 → G := Fin.cases 1 a

def gradient (a : Fin 5 → G) : Color sphere G where
  val i j := (potential a i)⁻¹ * potential a j
  property := by
    constructor
    · intro c hc i j l
      simp [mul_assoc]
    · intro i j _ m
      exact (m (edge_full ⟨i,rfl⟩ ⟨j,rfl⟩)).elim

/-- Gauge fixing at vertex zero gives the other five transports. -/
def fields : (Fin 5 → G) ≃ Color sphere G where
  toFun := gradient
  invFun f i := f.val 0 i.succ
  left_inv a := by
    funext i
    change (potential a 0)⁻¹ * potential a i.succ = _
    simp [potential]
  right_inv f := by
    let a : Fin 5 → G := fun i => f.val 0 i.succ
    have e (i : Fin 6) : potential a i = f.val 0 i := by
      cases i using Fin.cases with
      | zero => exact (f.property.flat.loop (edge_full ⟨0,rfl⟩ ⟨0,rfl⟩)).symm
      | succ i => rfl
    apply Subtype.ext
    funext i j
    change (potential a i)⁻¹ * potential a j = _
    rw [e,e]
    exact inv_mul_eq_iff_eq_mul.mpr
      (f.property.flat.triple ⟨0,rfl⟩ ⟨i,rfl⟩ ⟨j,rfl⟩).symm

theorem count (G : Type*) [Group G] [Fintype G] (t : Fintype (Color sphere G)) :
    @Fintype.card _ t = Fintype.card G ^ 5 := by
  let := t
  rw [← Fintype.card_congr fields]
  simp

theorem value {k : Type*} [Field k] [Fintype G] (M : Model G kˣ) :
    Z M sphere = (Fintype.card G : k)⁻¹ := by
  have h (f : Color sphere G) : amplitude M sphere f.val = 1 :=
    boundary_weight M f.property.flat
  unfold Z
  simp only [h, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Fintype.card_fin]
  rw [count G, Nat.cast_pow]
  by_cases hG : (Fintype.card G : k) = 0
  · simp [hG]
  · rw [pow_succ _ 5, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 5 hG), mul_one]

end Sphere
end CatLib.TwoCategory.StateSum
