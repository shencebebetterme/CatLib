/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:26:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.DistinctIntercepts

/-! # Moving all coordinates along one direction
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Finite J]
    {H D : k[X]} {P : Ideal k[X]} {u : J → k[X]}

variable {n : ℕ} {f g : Fin n → k[X]} {z : Fin n → k}
    {a b : Option (Edge n)} {i j : Fin n}

def GoodSlope (z : Fin n → k) : Prop := ∀ a, form z (some a) ≠ 0

theorem GoodSlope.inj (h : GoodSlope z) : Injective z :=
  fun i j e => by_contra fun t => h (some ⟨(i,j),t⟩) (sub_eq_zero.mpr e)

theorem slope {p : ℕ} [CharP k p] (pos : 0 < n) (large : n < p) :
    ∃ z : Fin n → k, GoodSlope z := by
  have hn : (n:k) ≠ 0 := fun e =>
    large.not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff k p _).mp e))
  let z : Fin n → k := fun i => eval 1 (diskLine k 1 univ i)
  have t (i) : z i = numbered k 1 i + eval 1 (diskOffset (n := n) k 1 univ) := by
    simp [z,diskLine,uncentered]
  have f : Injective z := fun _ _ eq =>
    (numbered_cluster (k := k) large 1 univ).inside (mem_univ _) (mem_univ _)
      (add_right_cancel (by rwa [← t,← t]))
  refine ⟨z,?_⟩
  rintro (_|e)
  · change ∑ i : Fin n, eval 1 (diskLine k 1 univ i) ≠ 0
    rw [← eval_finsetSum,disk_sum hn,eval_one]
    exact one_ne_zero
  exact sub_ne_zero.mpr (f.ne e.2)

def translate (f : Fin n → k[X]) (z : Fin n → k) (P : k[X]) (i : Fin n) : k[X] :=
  f i + C (z i)*P

theorem translate_eq (f : Fin n → k[X]) (z : Fin n → k) (P : k[X]) (a : Option (Edge n)) :
    form (translate f z P) (some a) =
      form f (some a) + C (form z (some a))*P := by
  rcases a with _|e
  · simp only [form,translate,Finset.sum_add_distrib,map_sum,Finset.sum_mul]
  simp only [form,translate,map_sub,sub_mul]
  abel

theorem intercept_zero {P : k[X]} (h : GoodSlope z) (r : k[X] →+* E)
    (eq : form (r ∘ translate f z P) (some a) = 0) :
    r (intercept f z a + P) = 0 := by
  rw [← form_map,translate_eq] at eq
  have t := congrArg (fun b => r (C (form z (some a))⁻¹) * b) eq
  rwa [mul_zero,← map_mul,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ (h a),map_one,
    one_mul] at t

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
