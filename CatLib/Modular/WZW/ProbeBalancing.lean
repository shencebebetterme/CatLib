/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:08:28 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedTwist
public import CatLib.Modular.WZW.ProbeTests
public import CatLib.Modular.WZW.Balancing

/-! # The twist and its inverse as tests on the closed alcove

Balancing compares a categorical sum over the closed labels to a
Verlinde sum over interior labels. The coefficients of the resulting
difference are real, so conjugation supplies the inverse twist test.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)
    {m : ℕ} (f : Fin m → Weight t (k+1))
local notation "D" => probeDifference hk a b f

theorem formal_twist_sum :
    ∑ c, t.verlinde k b a c * (c.qdim : ℂ) * c.twist =
    (a.qdim : ℂ) * t.character k b.val a * a.twist * b.twist := by
  have h := t.balancing k b a
  apply mul_left_cancel₀ (t.normalizedS_vacuum_ne_zero k (Weight.vacuum t k))
  simp_rw [mul_right_comm (t.verlinde k b a _) (↑(Weight.qdim _)) _, h]
  rw [character_alcove, t.normalizedS_vacuum_qdim k a]
  field_simp [a.qdim_pos.ne', t.normalizedS_vacuum_ne_zero k (Weight.vacuum t k)]

theorem star_probeDifference (x : Weight t (k+1)) :
    star ((D) x) = (D) x := by
  have real (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r
  simp only [probeDifference, star_sub, star_mul', star_sum, apply_ite star, star_zero,
    star_probeValue_zero, verlinde_real, real]

theorem twist_tests (hb : b.HasAlcoveCharacter)
    (he : ∑ i, t.probeValue k ((f i).closedModule hk) 0 * closedTwist k (f i) =
      t.probeValue k a.integrableModule 0 * t.probeValue k b.integrableModule a.val *
      a.twist * b.twist) :
    (fun x => closedTwist k x / a.twist) ∈ tests (D) ∧
    (fun x => (closedTwist k x / a.twist)⁻¹) ∈ tests (D) := by
  have h : ∑ x, (D) x * closedTwist k x = 0 := by
    simp only [probeDifference, sub_mul, sum_sub_distrib, mul_assoc, sum_mul,
      ite_mul, zero_mul, ← mul_sum]
    rw [sum_comm, sum_comm (s := univ (α := Weight t (k+1)))]
    simp only [sum_ite_eq, mem_univ, ite_true,closedTwist_closedLabel]
    simp only [← mul_assoc, he, formal_twist_sum, t.probeValue_integrable k b,
      b.actualCharacter_eq a hb]
    ring
  have ht : ∑ x, (D) x * (closedTwist k x / a.twist) = 0 := by
    simp_rw [← mul_div_assoc, ← sum_div,h,zero_div]
  refine ⟨ht,?_⟩
  change ∑ x, (D) x * (closedTwist k x / a.twist)⁻¹ = 0
  simpa only [star_sum,star_mul',star_probeDifference,star_div₀,star_closedTwist,star_twist,
    inv_div_inv,inv_div,star_zero] using congrArg star ht

end CatLib.WZW.DynkinType
