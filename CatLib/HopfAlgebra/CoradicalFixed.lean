/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:40:31 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalInjection

/-! # Finite-order coalgebra endomorphisms detected on the first coradical stage -/

@[expose] public section
noncomputable section
namespace CatLib
open Module WithConv
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [FiniteDimensional k C]
local notation "D" => WithConv (Module.Dual k C)

/-- A convolution subalgebra separating the first coradical stage is the entire dual. -/
theorem dual_subalgebra_eq_top (B : Subalgebra k (D))
    (h : ∀ x ∈ coalgebraCoradicalFiltration k C 1, (∀ a ∈ B, a.ofConv x = 0) → x = 0) :
    B = ⊤ := by
  let : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Dual k C)).symm
  suffices s : Function.Surjective B.val by
    exact top_unique fun a _ => by obtain ⟨b,rfl⟩ := s a; exact b.property
  refine surjective_of_surjective_mod_jacobson_sq_algHom (k := k) (A := B) (B := D) B.val ?_
  let I := Ring.jacobson (D) ^ 2
  let q := Ideal.Quotient.mkₐ k I
  let u := q.comp B.val
  change Function.Surjective u.toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra ne
  obtain ⟨φ,nz,kill⟩ := u.toLinearMap.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  let p := (φ.comp q.toLinearMap).comp (WithConv.linearEquiv k (Dual k C)).symm.toLinearMap
  let x := (Module.evalEquiv k C).symm p
  have e (a : D) : a.ofConv x = φ (q a) := Module.apply_evalEquiv_symm_apply k C a.ofConv p
  have first : x ∈ coalgebraCoradicalFiltration k C 1 := by
    apply (mem_coalgebraCoradicalFiltration k C 1 x).mpr
    intro a ha
    have z : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [e,z,map_zero]
  have hx := h x first fun a ha => (e a).trans (kill
    (show q a ∈ u.toLinearMap.range from ⟨⟨a,ha⟩,rfl⟩))
  apply nz
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I b
  change φ (q a) = 0
  rw [← e,hx,map_zero]

/-- Average functionals over a finite period. The fixed algebra separates
the first stage if the original operator fixes it pointwise. -/
theorem finite_order_eq_one_of_first (f : End k C) (g : D →ₐ[k] D)
    (pair : ∀ a x, (g a).ofConv x = a.ofConv (f x)) {n : ℕ}
    (hn : (n : k) ≠ 0) (ord : f ^ n = 1)
    (first : ∀ x ∈ coalgebraCoradicalFiltration k C 1, f x = x) : f = 1 := by
  let B := AlgHom.equalizer g (AlgHom.id k _)
  have top : B = ⊤ := by
    apply dual_subalgebra_eq_top
    intro x hx z
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro a
    let t (i : ℕ) := a.comp (f^i)
    let b := toConv (∑ i ∈ Finset.range n, t i)
    have hb : b ∈ B := by
      change g b = b
      apply WithConv.ext
      ext y
      rw [pair]
      have e : ∑ i ∈ Finset.range n, t (i+1) y = ∑ i ∈ Finset.range n, t i y := by
        have q := Finset.sum_range_succ' (fun i => t i y) n
        rw [Finset.sum_range_succ] at q
        have w : t n y = t 0 y := by simp [t,ord]
        rw [w] at q
        exact (add_right_cancel q).symm
      simpa only [b,ofConv_toConv,LinearMap.sum_apply,t,LinearMap.comp_apply,pow_succ,
        End.mul_apply] using e
    have fixed (i : ℕ) : (f ^ i) x = x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ,End.mul_apply,first x hx,ih]
    have e := z b hb
    simp only [b,LinearMap.sum_apply,t,LinearMap.comp_apply,fixed,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hn
  ext x
  apply (Module.evalEquiv k C).injective
  ext a
  have eq : g (toConv a) = toConv a := show toConv a ∈ B by rw [top]; trivial
  exact (pair (toConv a) x).symm.trans (congrArg (fun t : D => t.ofConv x) eq)

end CatLib
