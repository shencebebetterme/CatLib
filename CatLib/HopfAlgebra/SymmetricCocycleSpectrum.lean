/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:07:46 +08:00
-/
module

public import CatLib.HopfAlgebra.SymmetricCocycleDoubling
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Excluding the linear terms from a polynomial two-cocycle

A two-cocycle is constant on both coordinate axes. The projection removing
nonconstant terms supported on a single axis therefore fixes it. The terms
that remain have total degree zero or at least two. In characteristic zero
none of them have doubling eigenvalue two.
-/

@[expose] public section
noncomputable section
namespace SymmetricAlgebra.Cocycle

open TensorProduct Module.End
open scoped TensorProduct

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
local notation "S" => SymmetricAlgebra k V
local notation "T" => S ⊗[k] S
local notation "O" => (0 : V →ₗ[k] T)

/-- Remove the nonconstant parts on the two axes. -/
def mixed : T →ₗ[k] T :=
  LinearMap.id - ((eval₂ (left k V) O).toLinearMap - (eval₂ O O).toLinearMap)
    - ((eval₂ O (right k V)).toLinearMap - (eval₂ O O).toLinearMap)

theorem mixed_apply (u : T) :
    mixed k V u = u - (eval₂ (left k V) O u - eval₂ O O u) -
      (eval₂ O (right k V) u - eval₂ O O u) := rfl

theorem mixed_cocycle {u : T} (h : IsCocycle u) : mixed k V u = u := by
  have hx := h.eval (left k V) O O
  have hy := h.eval O O (right k V)
  simp only [add_zero, zero_add] at hx hy
  rw [mixed_apply, add_left_cancel hx, ← add_left_cancel hy, sub_self, sub_zero, sub_zero]

/-- A nonempty monomial vanishes at the origin and doubles according to
its positive degree. Only these two properties of a monomial are needed. -/
private def Positive (a : S) : Prop :=
  lift O a = 0 ∧ ∃ n : ℕ, lift (ι k V + ι k V) a = (2 : k) ^ (n + 1) • a

private theorem positive_mul {a b : S} (ha : Positive k V a) (hb : Positive k V b) :
    Positive k V (a * b) := by
  obtain ⟨za, m, hm⟩ := ha
  obtain ⟨_, n, hn⟩ := hb
  refine ⟨by rw [map_mul, za, zero_mul], m + 1 + n, ?_⟩
  rw [map_mul, hm, hn, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, ← Nat.add_assoc (m + 1) n 1]

private theorem span_positive :
    Submodule.span k {a : S | a = 1 ∨ Positive k V a} = ⊤ := by
  have h := congrArg Subalgebra.toSubmodule (adjoin_range_ι k V)
  rw [Algebra.adjoin_eq_span] at h
  change _ = (⊤ : Submodule k S) at h
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  intro a ha
  change a ∈ Submonoid.closure (Set.range (ι k V)) at ha
  change a = 1 ∨ Positive k V a
  induction ha using Submonoid.closure_induction with
  | one => exact Or.inl rfl
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    exact Or.inr ⟨lift_ι_apply O x, 0, by simp [two_smul]⟩
  | mul a b _ _ ha hb =>
    rcases ha with rfl | ha
    · rwa [one_mul]
    rcases hb with rfl | hb
    · rw [mul_one]; exact Or.inr ha
    exact Or.inr (positive_mul k V ha hb)

private theorem double_tmul (a b : S) :
    double k V (a ⊗ₜ[k] b) = lift (ι k V + ι k V) a ⊗ₜ[k] lift (ι k V + ι k V) b := by
  rw [double, eval₂_tmul, lift_double, lift_double,
    lift_left, lift_right, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable [CharZero k]

/-- Every mixed term has doubling eigenvalue different from two. -/
private theorem mixed_tmul {a b : S}
    (ha : a = 1 ∨ Positive k V a) (hb : b = 1 ∨ Positive k V b) :
    ∃ c : k, c ≠ 2 ∧ double k V (mixed k V (a ⊗ₜ[k] b)) = c • mixed k V (a ⊗ₜ[k] b) := by
  rcases ha with rfl | ⟨za, m, hm⟩ <;> rcases hb with rfl | ⟨zb, n, hn⟩
  · refine ⟨1, by norm_num, ?_⟩
    simp only [mixed_apply, eval₂_tmul, map_one, sub_self, sub_zero, one_smul, double_tmul]
  · refine ⟨1, by norm_num, ?_⟩
    simp [mixed_apply, zb, lift_right]
  · refine ⟨1, by norm_num, ?_⟩
    simp [mixed_apply, za, lift_left]
  · refine ⟨(2 : k) ^ (m + 1 + (n + 1)), ?_, ?_⟩
    · have h : (2 : ℕ) ^ 1 < 2 ^ (m + 1 + (n + 1)) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      rw [pow_one] at h
      exact_mod_cast h.ne'
    · simp only [mixed_apply, eval₂_tmul, za, zb, zero_mul, mul_zero, sub_zero, double_tmul,
        hm, hn, smul_tmul', tmul_smul, smul_smul, pow_add]
      rw [mul_comm]

/-- A cocycle belongs to the sum of all the eigenspaces other than
the one for the linear terms. No homogeneity assumption is needed. -/
theorem mem_iSup_eigenspace_ne_two {u : T} (h : IsCocycle u) :
    u ∈ ⨆ c ∈ {c : k | c ≠ 2}, eigenspace (double k V).toLinearMap c := by
  let E := ⨆ c ∈ {c : k | c ≠ 2}, eigenspace (double k V).toLinearMap c
  let N := E.comap (mixed k V)
  have axes (a b : S) (ha : a = 1 ∨ Positive k V a) (hb : b = 1 ∨ Positive k V b) :
      a ⊗ₜ[k] b ∈ N := by
    obtain ⟨c, hc, he⟩ := mixed_tmul k V ha hb
    show mixed k V (a ⊗ₜ[k] b) ∈ E
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc
      (mem_eigenspace_iff.mpr he))
  have extend (f : S →ₗ[k] T) (hf : ∀ a : S, a = 1 ∨ Positive k V a → f a ∈ N) :
      ∀ a, f a ∈ N := by
    have htop : ⊤ ≤ N.comap f := by
      rw [← span_positive k V, Submodule.span_le]
      exact fun a ha => hf a ha
    exact fun a => htop (Submodule.mem_top (x := a))
  have hu : u ∈ N := by
    clear h
    induction u using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => exact N.add_mem h₁ h₂
    | tmul a b =>
      exact extend (TensorProduct.mk k S S a) (fun y hy =>
        extend ((TensorProduct.mk k S S).flip y) (fun x hx => axes x y hx hy) a) b
  rw [← mixed_cocycle k V h]
  exact hu

end SymmetricAlgebra.Cocycle
