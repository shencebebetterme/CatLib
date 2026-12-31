/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:25:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WittArrangement
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Tame roots with prescribed residue -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

open Polynomial

omit [CharP K p] [PerfectRing K p] in
theorem choose_root [IsAlgClosed K] (pos : 0 < m) (a : Kˣ) : ∃ b : Kˣ, b^m = a := by
  obtain ⟨b,h⟩ := IsAlgClosed.exists_pow_nat_eq a.val pos
  have v : b ≠ 0 := fun z => a.ne_zero (h.symm.trans (by rw [z,zero_pow pos.ne']))
  exact ⟨Units.mk0 b v,Units.ext ((Units.val_pow_eq_pow_val _ _).trans h)⟩

theorem root_unit (pos : 0 < m) (tame : (m:K) ≠ 0) (c : (W p K)ˣ)
    (y : Kˣ) (root : y.val ^ m = constantCoeff c.val) :
    ∃ Y : (W p K)ˣ, Y ^ m = c ∧ constantCoeff Y.val = y.val := by
  obtain ⟨a,e⟩ := (witt (p := p) (K := K)).onto y.val
  let I := Ideal.span {(p : W p K)}
  let F := X^m - C c.val
  have z : F.eval a ∈ I := by
    rw [Ideal.mem_span_singleton,← witt.ker]
    simp only [F,eval_sub,eval_pow,eval_X,eval_C,map_sub,map_pow,e,root,sub_self]
  have u : IsUnit (F.derivative.eval a) := by
    apply isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (F.derivative.eval a) ≠ 0
    simpa only [F,derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,eval_natCast,
      eval_pow,eval_X,map_mul,map_natCast,map_pow,e] using mul_ne_zero tame (pow_ne_zero (m-1) y.ne_zero)
  obtain ⟨b,l,h⟩ := HenselianRing.is_henselian F (monic_X_pow_sub_C _ pos.ne') a z
    (u.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton,← witt.ker,map_sub,sub_eq_zero,e] at h
  have v := isUnit_of_coeff_zero_ne_zero b (show WittVector.constantCoeff b ≠ 0 from h.symm ▸ y.ne_zero)
  refine ⟨v.unit,Units.ext ?_,h⟩
  rw [Units.val_pow_eq_pow_val,v.unit_spec]
  simpa [IsRoot,F,sub_eq_zero] using l

omit [Fintype E] in
theorem root_family (pos : 0 < m) (tame : (m:K) ≠ 0)
    (red : reduce constantCoeff c = a) (root : ∀ d, y d ^ m = a d) :
    ∃ Y : E → (W p K)ˣ, (∀ d, Y d ^ m = c d) ∧ reduce constantCoeff Y = y := by
  have h (d) : (y d).val^m = constantCoeff (c d).val := by
    rw [← Units.val_pow_eq_pow_val,root,← red]
    rfl
  choose Y pow res using fun d => root_unit pos tame (c d) (y d) (h d)
  exact ⟨Y,pow,funext fun d => Units.ext (res d)⟩

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
