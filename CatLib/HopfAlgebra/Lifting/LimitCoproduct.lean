/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:23:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.AdicLimit
public import CatLib.HopfAlgebra.Lifting.CoproductStep

/-! # A coassociative coproduct on a fixed algebra lift

Starting with arbitrary linear lifts, the adic iteration produces
a multiplicative lift of any algebra map out of the special fiber.
For the coproduct, the coupled iteration also makes it coassociative.
Unitality follows from idempotence and separatedness.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {R k A H B D : Type*} [CommRing R] [IsDomain R] [Field k]
  [Ring A] [Algebra R A] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [IsSemisimpleRing H] [Ring B] [Algebra R B] [Ring D] [Algebra k D]
  {π : R →+* k} {t : R} {r : Reduction π A H} {s : Reduction π B D}
  [IsAdicComplete (Ideal.span {t}) R]

omit [IsDomain R] in
theorem idempotent_zero (h : Residue π t) {z : B} (hz : s.f z = 0) (idem : z*z = z) :
    z = 0 := by
  obtain ⟨y, hy⟩ := (s.kernel h _).mp hz
  refine eq_of_congruent (t := t) s.b fun n => ?_
  suffices ∃ x, z = t^(n+1) • x by simpa [Congruent] using this
  induction n with
  | zero => exact ⟨y, by simpa using hy⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨x*y, ?_⟩
    rw [pow_succ, mul_smul, ← mul_smul_comm, ← hy, ← smul_mul_assoc, ← hx, idem]

omit [IsDomain R] in
theorem unital {d : A →ₗ[R] B} (h : Residue π t) (h1 : s.f (d 1) = s.f 1)
    (hm : ∀ x y, d (x*y) = d x * d y) : d 1 = 1 := by
  have he : (1-d 1)*(1-d 1) = 1-d 1 := by
    rw [sub_mul, one_mul, mul_sub, mul_one, ← hm, one_mul, sub_self, sub_zero]
  exact (sub_eq_zero.mp (idempotent_zero (s := s) h
    (by rw [map_sub,h1,sub_self]) he)).symm

omit [IsDomain R] [FiniteDimensional k H] [IsSemisimpleRing H]
    [IsAdicComplete (Ideal.span {t}) R] in
theorem initial_mul (hr : ∀ x y, r.f (x*y) = r.f x * r.f y)
    (hs : ∀ x y, s.f (x*y) = s.f x * s.f y) (h : Residue π t)
    {ρ : H →ₐ[k] D} {d : A →ₗ[R] B} (hd : ∀ x, s.f (d x) = ρ (r.f x)) :
    MultiplicativeMod t d := by
  intro x y
  apply (s.kernel h _).mp
  rw [map_sub,hs,hd,hd,hd,hr,map_mul,sub_self]

theorem lift_multiplicative (hr : ∀ x y, r.f (x*y) = r.f x * r.f y)
    (hs : ∀ x y, s.f (x*y) = s.f x * s.f y) (h : Residue π t) (nt : t ≠ 0)
    (ρ : H →ₐ[k] D) :
    ∃ d : A →ₗ[R] B, (∀ x, s.f (d x) = ρ (r.f x)) ∧ ∀ x y, d (x*y) = d x * d y := by
  let := Free.of_basis s.b
  let P (w : R) (d : A →ₗ[R] B) := (∀ x, s.f (d x) = ρ (r.f x)) ∧ MultiplicativeMod w d
  have init : ∃ d, P t d := by
    obtain ⟨d,hd⟩ := r.lift s h ρ.toLinearMap
    exact ⟨d,hd,initial_mul hr hs h (ρ := ρ) hd⟩
  have step (n : ℕ) (d) (hd : P (t^(n+1)) d) :
      ∃ g, P (t^(n+2)) g ∧ ∀ x, Congruent (t^(n+1)) (g x) (d x) := by
    have hw := dvd_pow_self t (Nat.succ_ne_zero n)
    obtain ⟨g,hm,hg⟩ := multiplicative_step hr hs h hw hd.1 (pow_ne_zero _ nt) hd.2
    rw [pow_succ t (n+1)]
    exact ⟨g,⟨fun x => (((hg x).weaken hw).reduce s h).trans (hd.1 x), hm⟩, hg⟩
  obtain ⟨d,hd⟩ := lift_by_iteration s.b P init step
  refine ⟨d, fun x => ?_, fun x y => eq_of_congruent (t := t) s.b fun n => ?_⟩
  · obtain ⟨g,hg,hc⟩ := hd 0
    exact (((hc x).weaken (dvd_pow_self _ (by decide))).reduce s h).trans (hg.1 x)
  · obtain ⟨g,hg,hc⟩ := hd n
    exact hg.2.of_congruent hc x y

local notation "A₂" => A ⊗[R] A
local notation "Δ" => comul (R := k) (A := H)

theorem lift_coproduct (hr : ∀ x y, r.f (x*y) = r.f x * r.f y)
    (h : Residue π t) (nt : t ≠ 0) (co : IsCosemisimpleCoalgebra k H) :
    ∃ d : A →ₗ[R] A₂, (∀ x, (r.tensor r).f (d x) = (Δ) (r.f x)) ∧
      (∀ x y, d (x*y) = d x * d y) ∧ ∀ x, d.rTensor A (d x) = splitLast d (d x) := by
  let P (w : R) (d : A →ₗ[R] A₂) := (∀ x, (r.tensor r).f (d x) = (Δ) (r.f x)) ∧
    MultiplicativeMod w d ∧ CoassociativeMod w d
  have init : ∃ d, P t d := by
    obtain ⟨d,hd⟩ := r.lift (r.tensor r) h (Δ)
    refine ⟨d, hd, initial_mul hr (Reduction.tensor_mul hr hr) h
      (ρ := Bialgebra.comulAlgHom k H) hd, fun x => ?_⟩
    apply (((r.tensor r).tensor r).kernel h _).mp
    rw [map_sub, Reduction.rTensor r hd, Reduction.split r hd, hd, splitLast_diag]
    exact sub_self _
  have step (n : ℕ) (d) (hd : P (t^(n+1)) d) :
      ∃ g, P (t^(n+2)) g ∧ ∀ x, Congruent (t^(n+1)) (g x) (d x) := by
    have hw := dvd_pow_self t (Nat.succ_ne_zero n)
    obtain ⟨g,hm,hc,hg⟩ := coproduct_step hr h co hw (pow_ne_zero _ nt) hd.1 hd.2.1 hd.2.2
    rw [pow_succ t (n+1)]
    exact ⟨g,⟨fun x => (((hg x).weaken hw).reduce (r.tensor r) h).trans (hd.1 x), hm,hc⟩, hg⟩
  obtain ⟨d,hd⟩ := lift_by_iteration (r.tensor r).b P init step
  refine ⟨d, fun x => ?_, fun x y => eq_of_congruent (t := t) (r.tensor r).b fun n => ?_,
    fun x => eq_of_congruent (t := t) ((r.tensor r).tensor r).b fun n => ?_⟩
  · obtain ⟨g,hg,hc⟩ := hd 0
    exact (((hc x).weaken (dvd_pow_self _ (by decide))).reduce (r.tensor r) h).trans (hg.1 x)
  · obtain ⟨g,hg,hc⟩ := hd n
    exact hg.2.1.of_congruent hc x y
  · obtain ⟨g,hg,hc⟩ := hd n
    exact hg.2.2.of_congruent hc x

end CatLib.HopfLifting
