/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:08:04 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightScalar
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Implementers on orthogonal subgroups

When the weight kills the commutator pairing between two subgroups,
their spans commute. Conjugation on their join is therefore implemented
by the product of the two implementers.
-/

public section
namespace CatLib.ProjectiveRep.WeightModel
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K B C : Subgroup E} {χ : E → kˣ}
  {D : Type*} [Ring D] [Algebra k D] (M : WeightModel G A χ D)

/-- It suffices to check the intertwining identity on the generating subgroups. -/
theorem intertwines_sup (kg : K ≤ G) (join : B ⊔ C = K) {x : E}
    (nx : x ∈ normalizer (B : Set E)) (ny : x ∈ normalizer (C : Set E)) {v : D}
    (left : ∀ t ∈ B, v * M.ρ t = M.ρ (conj x t) * v)
    (right : ∀ t ∈ C, v * M.ρ t = M.ρ (conj x t) * v) :
    ∀ t ∈ K, v * M.ρ t = M.ρ (conj x t) * v := by
  have nxk : x ∈ normalizer (K : Set E) := by
    rw [← join]
    exact inf_normalizer_le_normalizer_sup B C ⟨nx, ny⟩
  have hK : Subgroup.closure ((B : Set E) ∪ (C : Set E)) = K :=
    (sup_eq_closure B C).symm.trans join
  intro t ht
  rw [← hK] at ht
  induction ht using Subgroup.closure_induction'' with
  | one => simp [M.one]
  | mem z hz => exact hz.elim (left z) (right z)
  | inv_mem z hz =>
    exact hz.elim (fun h => left _ (B.inv_mem h)) (fun h => right _ (C.inv_mem h))
  | mul a b ha hb ia ib =>
    have ak : a ∈ K := hK.le ha
    have bk : b ∈ K := hK.le hb
    have ax : conj x a ∈ K := (mem_normalizer_iff.mp nxk a).mp ak
    have bx : conj x b ∈ K := (mem_normalizer_iff.mp nxk b).mp bk
    rw [map_mul, M.mul (kg ak) (kg bk), M.mul (kg ax) (kg bx),
      ← mul_assoc, ia, mul_assoc, ib, mul_assoc]

variable (kg : K ≤ G) (ab : ⁅K,K⁆ ≤ A) (bk : B ≤ K) (ck : C ≤ K)
  (orth : ∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1)
include kg ab bk ck orth

/-- Orthogonality of the commutator pairing makes the two spans commute. -/
theorem commute_orthogonal {u v : D} (hu : u ∈ M.space B) (hv : v ∈ M.space C) :
    Commute u v := by
  induction u, hu using M.induction with
  | base b hb =>
    induction v, hv using M.induction with
    | base c hc =>
      have h := M.conj_mul (kg (ck hc)) (kg (bk hb))
      rw [M.commutator (kg (ck hc)) (kg (bk hb)) (ab (commutator_mem_commutator (ck hc) (bk hb))),
        orth c hc b hb, Units.val_one, one_smul] at h
      exact h
    | zero => exact Commute.zero_right _
    | add _ _ _ _ e f => exact e.add_right f
    | smul t _ _ e => exact e.smul_right t
  | zero => exact Commute.zero_left _
  | add _ _ _ _ e f => exact e.add_left f
  | smul t _ _ e => exact e.smul_left t

/-- Multiply the two implementers to obtain one for the join. -/
theorem implements_orthogonal (join : B ⊔ C = K) {x : E}
    (nx : x ∈ normalizer (B : Set E)) (ny : x ∈ normalizer (C : Set E))
    {u v : Dˣ} (i : M.Implements B x u) (j : M.Implements C x v) :
    M.Implements K x (u*v) := by
  refine ⟨M.mul_mem kg (M.mono bk i.mem) (M.mono ck j.mem), ?_, ?_⟩
  · rw [mul_inv_rev, Units.val_mul]
    exact M.mul_mem kg (M.mono ck j.inv) (M.mono bk i.inv)
  apply M.intertwines_sup kg join nx ny
  · intro z hz
    have comm := M.commute_orthogonal kg ab bk ck orth (M.mem hz) j.mem
    rw [Units.val_mul, mul_assoc, ← comm.eq, ← mul_assoc, i.act z hz, mul_assoc]
  · intro z hz
    have h : conj x z ∈ C := (mem_normalizer_iff.mp ny z).mp hz
    have comm := M.commute_orthogonal kg ab bk ck orth i.mem (M.mem h)
    rw [Units.val_mul, mul_assoc, j.act z hz, ← mul_assoc, comm.eq, mul_assoc]

end CatLib.ProjectiveRep.WeightModel
