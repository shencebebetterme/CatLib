/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:04:57 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightImplementer

/-! # The scalar ambiguity of implementers

Two implementers of one automorphism differ by a scalar. In particular
commuting automorphisms have implementers commuting up to a scalar.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

theorem commutes_of_mem {a : E} (ha : a ∈ A) (t : D) : Commute (M.ρ a) t := by
  show M.ρ a * t = t * M.ρ a
  rw [M.scalar ha, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem conj_mul {x y : E} (hx : x ∈ G) (hy : y ∈ G) :
    M.ρ (conj x y) * M.ρ x = M.ρ x * M.ρ y := by
  rw [M.conj_eq hx hy, mul_assoc _ (M.ρ x⁻¹), M.inv_mul hx, mul_one]

namespace Implements
variable {M : WeightModel G A χ D} {x y : E} {u v : Dˣ}

theorem on_space (i : M.Implements K x u) (hx : x ∈ G) (kg : K ≤ G)
    {a : D} (ha : a ∈ M.space K) :
    (u : D) * a = (M.ρ x * a * M.ρ x⁻¹) * u := by
  induction a, ha using M.induction with
  | base t ht => rw [i.act _ ht, M.conj_eq hx (kg ht)]
  | zero => simp
  | add _ _ _ _ e f => rw [mul_add, e, f, mul_add, add_mul, add_mul]
  | smul c _ _ e => rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, e]

theorem mul (i : M.Implements K x u) (j : M.Implements K y v)
    (kg : K ≤ G) (ny : y ∈ normalizer (K : Set E)) : M.Implements K (x*y) (u*v) := by
  refine ⟨M.mul_mem kg i.mem j.mem, ?_, ?_⟩
  · rw [mul_inv_rev, Units.val_mul]
    exact M.mul_mem kg j.inv i.inv
  intro t ht
  have h : conj y t ∈ K := (mem_normalizer_iff.mp ny _).mp ht
  rw [Units.val_mul, mul_assoc, j.act t ht, ← mul_assoc, i.act _ h,
    map_mul, MulAut.mul_apply, mul_assoc]

theorem pow (i : M.Implements K x u) (kg : K ≤ G) (nx : x ∈ normalizer (K : Set E))
    (m : ℕ) : M.Implements K (x^m) (u^m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨M.one_mem K, by rw [inv_one]; exact M.one_mem K, fun t _ => by simp⟩
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul i kg nx

theorem scalar [Finite E] (i : M.Implements K x u) (j : M.Implements K x v)
    (kg : K ≤ G) (full : NoRegularCosets K A χ) (ord : (Nat.card G : k) ≠ 0) :
    ∃ c : k, (u : D) = c • (v : D) := by
  let := Fintype.ofFinite K
  let z := (↑v⁻¹ : D) * u
  have hz := M.mul_mem kg j.inv i.mem
  have e (t : K) : M.ρ t.val * z * M.ρ t.val⁻¹ = z := by
    apply v.isUnit.mul_right_inj.mp
    have vz : (v : D) * z = u := by simp [z]
    rw [← mul_assoc, ← mul_assoc, j.act _ t.property, mul_assoc _ (v : D), vz,
      ← i.act _ t.property, mul_assoc, M.mul_inv (kg t.property), mul_one]
  have avg := M.avg_eq kg full hz
  change M.avg K z = (Nat.card K : k) • M.τ z • (1 : D) at avg
  unfold WeightModel.avg at avg
  simp only [e, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k] at avg
  have sc : z = M.τ z • (1 : D) := (smul_right_injective _ (card_ne kg ord)) avg
  refine ⟨M.τ z, ?_⟩
  have left := congrArg (fun a => (v : D) * a) sc
  simpa only [z, mul_smul_comm, mul_one, ← mul_assoc, Units.mul_inv, one_mul] using left

/-- Multiplication of x by a member of A does not change its action. -/
theorem of_mul (i : M.Implements K x u) {a : E} (ha : a ∈ A) (ag : A ≤ G) (kg : K ≤ G)
    (nx : x ∈ normalizer (K : Set E)) : M.Implements K (a*x) u := by
  refine ⟨i.mem, i.inv, fun t ht => ?_⟩
  have h : conj x t ∈ G := kg ((mem_normalizer_iff.mp nx _).mp ht)
  rw [i.act _ ht, map_mul, MulAut.mul_apply, M.conj_eq (ag ha) h,
    (M.commutes_of_mem ha _).eq, mul_assoc _ (M.ρ a), M.mul_inv (ag ha), mul_one]

theorem scalar_commutator [Finite E] (i : M.Implements K x u) (j : M.Implements K y v)
    (ag : A ≤ G) (kg : K ≤ G) (full : NoRegularCosets K A χ) (ord : (Nat.card G : k) ≠ 0)
    (nx : x ∈ normalizer (K : Set E)) (ny : y ∈ normalizer (K : Set E)) (comm : ⁅x,y⁆ ∈ A) :
    ∃ c : k, (u : D) * v = c • ((v : D) * u) := by
  have h := (j.mul i kg nx).of_mul comm ag kg ((normalizer _).mul_mem ny nx)
  rw [show ⁅x,y⁆ * (y*x) = x*y by rw [commutatorElement_def]; group] at h
  exact (i.mul j kg ny).scalar h kg full ord

end Implements

end WeightModel
end CatLib.ProjectiveRep
