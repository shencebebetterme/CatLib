/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:46:45 +08:00
-/
module

public import CatLib.AlgebraicGeometry.ResidueKernel
public import Mathlib.Data.Matrix.Basic

/-! # Lifting inverse matrices on two different path supports

The matrices are indexed by all potential paths. Identity on an allowed
path set is a diagonal projector, not necessarily the full identity matrix.
The one-step inverse correction works inside these two projectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.ResidueKernel
open Matrix

variable {S T k ι : Type} [CommRing S] [CommRing T] [Field k] [Fintype ι] [DecidableEq ι]
    {π : S →+* T} {r : T →+* k}

/-- Identity on permitted paths, extended by zero. -/
def mask (R : Type) [CommRing R] (l : ι → Bool) : Matrix ι ι R :=
  diagonal fun i => if l i then 1 else 0

omit [Fintype ι] in
theorem mask_apply (l : ι → Bool) (i j : ι) :
    mask S l i j = if i = j ∧ l i then 1 else 0 := by
  simp [mask,diagonal_apply,ite_and]

private theorem map_mask (l : ι → Bool) : π.mapMatrix (mask S l) = mask T l := by
  ext i j
  change π (mask S l i j) = _
  rw [mask_apply,mask_apply,apply_ite π,map_one,map_zero]

private theorem mask_relations {l t : ι → Bool} {A : Matrix ι ι S}
    (hA : ∀ i j, A i j ≠ 0 → l i ∧ t j) :
    mask S l * A = A ∧ A * mask S t = A := by
  constructor
  · ext i j
    by_cases h : A i j = 0
    · simp [mask,diagonal_mul,h]
    · simp [mask,diagonal_mul,(hA i j h).1]
  · ext i j
    by_cases h : A i j = 0
    · simp [mask,mul_diagonal,h]
    · simp [mask,mul_diagonal,(hA i j h).2]

private theorem idempotent (l : ι → Bool) : mask S l * mask S l = mask S l := by
  apply (mask_relations (l := l) (t := l) _).1
  intro i j h
  by_cases e : i = j
  · subst j
    simp [mask_apply] at h
    exact ⟨h.1,h.1⟩
  · simp [mask_apply,e] at h

private theorem square_zero (hk : ResidueKernel π (r.comp π)) (A : Matrix ι ι S)
    (hA : π.mapMatrix A = 0) : A * A = 0 := by
  have zero (i j : ι) : π (A i j) = 0 := congrArg (fun M => M i j) hA
  ext i j
  rw [mul_apply,zero_apply]
  exact Finset.sum_eq_zero fun l _ => hk.small _ _ (by rw [RingHom.comp_apply,zero,map_zero]) (zero l j)

private theorem right_correction {l : ι → Bool} {A H : Matrix ι ι S}
    (ha : mask S l * A = A) (hh : H * mask S l = H)
    (hs : (mask S l - A*H) * (mask S l - A*H) = 0) :
    A * (H + H - H*A*H) = mask S l := by
  rw [sub_mul,mul_sub,mul_sub,idempotent,← mul_assoc,ha,mul_assoc A H (mask S l),hh] at hs
  rw [mul_sub,mul_add,← mul_assoc,← mul_assoc]
  rw [← mul_assoc] at hs
  symm
  apply sub_eq_zero.mp
  convert hs using 1
  abel

theorem inverse_on_support (hk : ResidueKernel π (r.comp π))
    (s : T → S) (hs : Function.RightInverse s π) (h₀ : s 0 = 0)
    (l t : ι → Bool) (A : Matrix ι ι S) (B : Matrix ι ι T)
    (hA : ∀ i j, A i j ≠ 0 → l i ∧ t j) (hB : ∀ i j, B i j ≠ 0 → t i ∧ l j)
    (hl : π.mapMatrix A * B = mask T l) (ht : B * π.mapMatrix A = mask T t) :
    ∃ V : Matrix ι ι S, (∀ i j, V i j ≠ 0 → t i ∧ l j) ∧ π.mapMatrix V = B ∧
      A * V = mask S l ∧ V * A = mask S t := by
  let H := B.map s
  have hH (i j : ι) (h : H i j ≠ 0) : t i ∧ l j := by
    apply hB i j
    intro he
    exact h (by simp [H,he,h₀])
  have eq : π.mapMatrix H = B := by ext i j; exact hs (B i j)
  obtain ⟨la,at'⟩ := mask_relations hA
  obtain ⟨th,hl'⟩ := mask_relations hH
  refine ⟨H + H - H*A*H,?_,?_,?_,?_⟩
  · intro i j h
    constructor
    · by_contra hn
      have e : mask S t * (H + H - H*A*H) = H + H - H*A*H := by
        rw [mul_sub,mul_add,← mul_assoc,← mul_assoc,th]
      apply h
      rw [← e]
      simp [mask,diagonal_mul,hn]
    · by_contra hn
      have e : (H + H - H*A*H) * mask S l = H + H - H*A*H := by
        rw [sub_mul,add_mul,mul_assoc H A H,mul_assoc H (A*H),mul_assoc A H,hl']
      apply h
      rw [← e]
      simp [mask,mul_diagonal,hn]
  · rw [map_sub,map_add,map_mul,map_mul,eq,ht,(mask_relations hB).1,add_sub_cancel_right]
  · apply right_correction la hl'
    exact square_zero hk _ (by rw [map_sub,map_mul,map_mask,eq,hl,sub_self])
  · have hh : (mask S t - H*A) * (mask S t - H*A) = 0 :=
      square_zero hk _ (by rw [map_sub,map_mul,map_mask,eq,ht,sub_self])
    have hc := right_correction th at' hh
    simpa only [mul_sub,sub_mul,mul_add,add_mul,mul_assoc] using hc

end CatLib.Affine.ResidueKernel
