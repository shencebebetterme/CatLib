/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:01:32 +08:00
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting coalgebra injections on the first coradical stage (EGNO 1.13.8)

Lifting products modulo successive radical powers proves the ring-theoretic
criterion. For a coalgebra element `x`, the iterated coproduct gives a finite
set of coordinates controlling all pairings `(b * a * c)(x)` as `a` varies.
This yields a finite-dimensional quotient of the convolution algebra whose
dual consists of evaluations at coalgebra elements. Applying the ring criterion
to each such quotient handles arbitrary coalgebras.
-/

@[expose] public section
noncomputable section

namespace CatLib

open Function WithConv
open scoped Classical

section Ring

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (I : Ideal B)

/-- Lift elements of a power one step further, starting from lifts modulo
the square of an ideal. The two factors must remain in their given order. -/
theorem lift_ideal_power (h : ∀ b : B, ∃ a : A, b - f a ∈ I ^ 2)
    (n : ℕ) (b : B) (hb : b ∈ I ^ n) : ∃ a : A, b - f a ∈ I ^ (n + 1) := by
  induction n generalizing b with
  | zero =>
    obtain ⟨a, ha⟩ := h b
    exact ⟨a, Ideal.pow_le_pow_right (by decide : 0 + 1 ≤ 2) ha⟩
  | succ n ih =>
    rw [Submodule.pow_succ] at hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro x hx y hy
      obtain ⟨a, ha⟩ := ih x hx
      obtain ⟨c, hc⟩ := h y
      have hf : f a ∈ I ^ n := by
        simpa using sub_mem hx (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
      refine ⟨a * c, ?_⟩
      have h₁ : (x - f a) * y ∈ I ^ (n + 1 + 1) := Ideal.mul_mem_mul ha hy
      have h₂ : f a * (y - f c) ∈ I ^ (n + 2) := by
        rw [Submodule.pow_add _ (by decide : 2 ≠ 0)]
        exact Ideal.mul_mem_mul hf hc
      rw [map_mul, show x * y - f a * f c = (x - f a) * y + f a * (y - f c) by
        rw [sub_mul, mul_sub]; abel]
      exact add_mem h₁ h₂
    · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩

/-- EGNO 1.13.8, algebraic step. Surjectivity modulo the square of a
nilpotent ideal suffices for surjectivity of a ring map. -/
theorem surjective_of_surjective_mod_square (nil : IsNilpotent I)
    (h : ∀ b : B, ∃ a : A, b - f a ∈ I ^ 2) : Surjective f := by
  have approx (n : ℕ) (b : B) : ∃ a, b - f a ∈ I ^ n := by
    induction n with
    | zero => exact ⟨0, by simp [Submodule.pow_zero]⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨c, hc⟩ := lift_ideal_power f I h n _ ha
      exact ⟨a + c, by rw [map_add, ← sub_sub]; exact hc⟩
  obtain ⟨n, hn⟩ := nil
  intro b
  obtain ⟨a, ha⟩ := approx n b
  rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

/-- The noncommutative ring form of the radical-square criterion. Only the
target needs to be Artinian. -/
theorem surjective_of_surjective_mod_jacobson_sq [IsArtinianRing B]
    (h : Surjective ((Ideal.Quotient.mk (Ring.jacobson B ^ 2)).comp f)) : Surjective f := by
  apply surjective_of_surjective_mod_square f (Ring.jacobson B) IsSemiprimaryRing.isNilpotent
  intro b
  obtain ⟨a, ha⟩ := h (Ideal.Quotient.mk _ b)
  exact ⟨a, Ideal.Quotient.eq.mp ha.symm⟩

end Ring

/-- EGNO's formulation for algebras. The source may be infinite-dimensional. -/
theorem surjective_of_surjective_mod_jacobson_sq_algHom {k A B : Type*} [Field k]
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] [FiniteDimensional k B]
    (f : A →ₐ[k] B)
    (h : Surjective ((Ideal.Quotient.mkₐ k (Ring.jacobson B ^ 2)).comp f)) : Surjective f := by
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  exact surjective_of_surjective_mod_jacobson_sq f.toRingHom h

universe u

section Coalgebra

variable (k : Type*) [Field k] (C : Type u) [AddCommGroup C] [Module k C] [Coalgebra k C]

local notation "ConvDual" => WithConv (C →ₗ[k] k)

/-- The dual description of the coradical filtration (EGNO Exercise 1.13.3(i)).
Stage `n` annihilates the `(n+1)`st power of the Jacobson radical of the
convolution algebra. This definition makes sense also for infinite coalgebras. -/
def coalgebraCoradicalFiltration (n : ℕ) : Submodule k C :=
  (((Ring.jacobson ConvDual ^ (n + 1) : Ideal ConvDual).restrictScalars k).map
    (WithConv.linearEquiv k (C →ₗ[k] k)).toLinearMap).dualCoannihilator

theorem mem_coalgebraCoradicalFiltration (n : ℕ) (x : C) :
    x ∈ coalgebraCoradicalFiltration k C n ↔
      ∀ a ∈ (Ring.jacobson ConvDual ^ (n + 1) : Ideal ConvDual), a.ofConv x = 0 := by
  rw [coalgebraCoradicalFiltration, Submodule.mem_dualCoannihilator]
  exact ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩

/-- Increasing the allowed power enlarges the annihilator. -/
theorem coalgebraCoradicalFiltration_mono : Monotone (coalgebraCoradicalFiltration k C) := by
  intro m n h x hx
  rw [mem_coalgebraCoradicalFiltration] at hx ⊢
  exact fun a ha => hx a (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1) ha)

namespace Coradical

variable {C}

/-- The largest two-sided ideal of the convolution algebra on which
evaluation at `x` vanishes. -/
def evaluationIdeal (x : C) : Ideal ConvDual where
  carrier := {a | ∀ b c : ConvDual, (b * a * c).ofConv x = 0}
  zero_mem' := by intro b c; simp
  add_mem' := by
    intro a a' ha ha' b c
    simp only [mul_add, add_mul, WithConv.ofConv_add, LinearMap.add_apply, ha b c, ha' b c,
      add_zero]
  smul_mem' := by
    intro r a ha b c
    change (b * (r * a) * c).ofConv x = 0
    rw [← mul_assoc]
    exact ha (b * r) c

instance (x : C) : (evaluationIdeal k x).IsTwoSided := by
  constructor
  intro a b ha u v
  change (u * (a * b) * v).ofConv x = 0
  rw [← mul_assoc u, mul_assoc]
  exact ha u (b * v)

theorem eval_zero {x : C} {a : ConvDual} (h : a ∈ evaluationIdeal k x) : a.ofConv x = 0 := by
  simpa using h 1 1

/-- The coefficients occurring in an iterated coproduct detect the quotient
by the evaluation ideal. In particular only finitely many coordinates matter. -/
theorem exists_finite_coordinates (x : C) :
    ∃ (ι : Type u) (_ : Finite ι) (v : ι → C), ∀ a : ConvDual,
      (∀ i, a.ofConv (v i) = 0) → a ∈ evaluationIdeal k x := by
  let r := Coalgebra.Repr.arbitrary k x
  let s (i : r.index) := Coalgebra.Repr.arbitrary k (r.left i)
  refine ⟨Σ i : r.index, (s i).index, inferInstance, fun p => (s p.1).right p.2, ?_⟩
  intro a ha b c
  rw [r.convMul_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [(s ⟨i, hi⟩).convMul_apply]
  have z : ∑ j ∈ (s ⟨i, hi⟩).index,
      b.ofConv ((s ⟨i, hi⟩).left j) * a.ofConv ((s ⟨i, hi⟩).right j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [show a.ofConv ((s ⟨i, hi⟩).right j) = 0 from
      ha ⟨⟨i, hi⟩, ⟨j, hj⟩⟩, mul_zero]
  rw [z, zero_mul]

/-- The finite quotient of the dual algebra detected by an element of `C`. -/
theorem finite_quotient (x : C) : FiniteDimensional k (ConvDual ⧸ evaluationIdeal k x) := by
  obtain ⟨ι, fi, v, hv⟩ := exists_finite_coordinates k x
  let e : ConvDual →ₗ[k] ι → k := LinearMap.pi fun i =>
    (LinearMap.applyₗ (R := k) (v i)).comp (WithConv.linearEquiv k _).toLinearMap
  let q := (Ideal.Quotient.mkₐ k (evaluationIdeal k x)).toLinearMap
  have le : e.ker ≤ q.ker := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hv a fun i => congrFun (LinearMap.mem_ker.mp ha) i)
  have : FiniteDimensional k (ConvDual ⧸ e.ker) :=
    FiniteDimensional.of_injective e.quotKerEquivRange.toLinearMap e.quotKerEquivRange.injective
  apply Module.Finite.of_surjective (e.ker.liftQ q le)
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (evaluationIdeal k x) b
  exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- Every linear form on the finite quotient pulls back to evaluation at a
coalgebra element, even when the full dual does not have this property. -/
theorem exists_eval (x : C) (p : ConvDual →ₗ[k] k) (hp : ∀ a ∈ evaluationIdeal k x, p a = 0) :
    ∃ y : C, ∀ a : ConvDual, a.ofConv y = p a := by
  obtain ⟨ι, fi, v, hv⟩ := exists_finite_coordinates k x
  let E : C →ₗ[k] ConvDual →ₗ[k] k :=
    (WithConv.linearEquiv k (C →ₗ[k] k)).toLinearMap.dualMap.comp (Module.Dual.eval k C)
  have mem : p ∈ Submodule.span k (Set.range fun i => E (v i)) := by
    apply mem_span_of_iInf_ker_le_ker
    intro a ha
    exact hp a (hv a fun i => ((Submodule.mem_iInf _).mp ha i))
  have le : Submodule.span k (Set.range fun i => E (v i)) ≤ E.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  obtain ⟨y, rfl⟩ := le mem
  exact ⟨y, fun _ => rfl⟩

private theorem map_jacobson_pow {R S : Type*} [Ring R] [Ring S] (q : R →+* S)
    [RingHomSurjective q] (n : ℕ) {a : R} (ha : a ∈ Ring.jacobson R ^ n) :
    q a ∈ Ring.jacobson S ^ n := by
  induction n generalizing a with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    rw [Submodule.pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih hb) (Ring.le_comap_jacobson q hc)
    · intro b c hb hc
      rw [map_add]
      exact add_mem hb hc

variable {D : Type*} [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- Injectivity on the first stage forces the transpose to be surjective
after passage to each finite quotient detected by an element of the source. -/
theorem surjective_on_quotient (f : C →ₗc[k] D)
    (hf : Set.InjOn f (coalgebraCoradicalFiltration k C 1)) (x : C) :
    Surjective ((Ideal.Quotient.mkₐ k (evaluationIdeal k x)).comp (f.convPrecomp (A := k))) := by
  let I := evaluationIdeal k x
  let B := ConvDual ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  let J := Ring.jacobson B ^ 2
  let t := (Ideal.Quotient.mkₐ k J).comp q
  let u := t.comp (f.convPrecomp (A := k))
  have : FiniteDimensional k B := finite_quotient k x
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  apply surjective_of_surjective_mod_jacobson_sq (q.comp (f.convPrecomp (A := k))).toRingHom
  change Surjective u.toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra ne
  obtain ⟨φ, nz, kill⟩ := u.toLinearMap.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  let p := φ.comp t.toLinearMap
  obtain ⟨y, hy⟩ := exists_eval k x p (by
    intro a ha
    have z : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change φ (Ideal.Quotient.mkₐ k J (q a)) = 0
    rw [z, map_zero, map_zero])
  have first : y ∈ coalgebraCoradicalFiltration k C 1 := by
    apply (mem_coalgebraCoradicalFiltration k C 1 y).2
    intro a ha
    rw [hy]
    have z : Ideal.Quotient.mkₐ k J (q a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (map_jacobson_pow (Ideal.Quotient.mk I) 2 ha)
    change φ (Ideal.Quotient.mkₐ k J (q a)) = 0
    rw [z, map_zero]
  have fy : f y = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff k _).1
    intro g
    change (f.convPrecomp (A := k) (toConv g)).ofConv y = 0
    rw [hy]
    exact kill (show u.toLinearMap (toConv g) ∈ u.toLinearMap.range from ⟨_, rfl⟩)
  have yz : y = 0 := hf first (Submodule.zero_mem _) (fy.trans (map_zero f).symm)
  apply nz
  apply LinearMap.ext
  intro b
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mkₐ_surjective k J).comp
    (Ideal.Quotient.mkₐ_surjective k I) b
  change p a = 0
  rw [← hy, yz, map_zero]

end Coradical

/-- Every coalgebra element lies in a finite coradical stage. The exponent
comes from the radical of the particular finite quotient detecting it. -/
theorem coalgebraCoradicalFiltration_exhaustive (x : C) :
    ∃ n, x ∈ coalgebraCoradicalFiltration k C n := by
  let I := Coradical.evaluationIdeal k x
  let B := ConvDual ⧸ I
  have : FiniteDimensional k B := Coradical.finite_quotient k x
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson B))
  refine ⟨n, (mem_coalgebraCoradicalFiltration k C n x).2 ?_⟩
  intro a ha
  have h := Coradical.map_jacobson_pow (Ideal.Quotient.mk I) n
    (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
  change Ideal.Quotient.mk I a ∈ Ring.jacobson B ^ n at h
  rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h
  exact Coradical.eval_zero k h

variable {C} {D : Type*} [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- EGNO Proposition 1.13.8. A coalgebra map is injective if it is injective
on the first coradical stage, expressed as the annihilator of the square
of the dual Jacobson radical. No finite-dimensionality assumption is needed. -/
theorem injective_of_injOn_coradical_one (f : C →ₗc[k] D)
    (hf : Set.InjOn f (coalgebraCoradicalFiltration k C 1)) : Injective f := by
  suffices h : ∀ x : C, f x = 0 → x = 0 from by
    intro x y hxy
    exact sub_eq_zero.mp (h (x - y) (by rw [map_sub, hxy, sub_self]))
  intro x hx
  apply (Module.forall_dual_apply_eq_zero_iff k x).1
  intro g
  let q := Ideal.Quotient.mkₐ k (Coradical.evaluationIdeal k x)
  obtain ⟨a, ha⟩ := Coradical.surjective_on_quotient k f hf x (q (toConv g))
  have mem : toConv g - f.convPrecomp (A := k) a ∈ Coradical.evaluationIdeal k x :=
    Ideal.Quotient.eq.mp ha.symm
  have z := Coradical.eval_zero k mem
  change g x - a.ofConv (f x) = 0 at z
  simpa [hx] using z

end Coalgebra

end CatLib
