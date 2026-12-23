/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:39:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.OscillatorPowers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import CatLib.HopfAlgebra.Kernel
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Simple-root power relations alone do not give the finite quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
variable {k ι : Type*} [Field k] (D : Datum k ι) (l : ℕ)

/-- Only the additional relations explicitly displayed at the start of
Etingof–Gelaki §5, with no powers imposed on nonsimple root vectors. -/
inductive SimplePower : U D → Prop
  | pos (i : ι) : SimplePower (E D i ^ l)
  | neg (i : ι) : SimplePower (F D i ^ l)
  | torus (i : ι) : SimplePower (K D i ^ l - 1)

def simpleIdeal := TwoSidedIdeal.span {x | SimplePower D l x}
abbrev SimpleQuotient := U D ⧸ (simpleIdeal D l).asIdeal
def project : U D →ₐ[k] SimpleQuotient D l := Ideal.Quotient.mkₐ k _

theorem simple_powers (i : ι) : project D l (E D i) ^ l = 0 ∧
    project D l (F D i) ^ l = 0 ∧ project D l (K D i) ^ l = 1 := by
  have e (x : U D) (hx : SimplePower D l x) : project D l x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ simpleIdeal D l from TwoSidedIdeal.subset_span hx)
  have t := e _ (.torus i)
  rw [map_sub,map_pow,map_one,sub_eq_zero] at t
  rw [← map_pow,← map_pow]
  exact ⟨e _ (.pos i),e _ (.neg i),t⟩

def powerLift {B : Type*} [Ring B] [Algebra k B] (f : U D →ₐ[k] B)
    (e : ∀ i, f (E D i)^l = 0) (a : ∀ i, f (F D i)^l = 0) (t : ∀ i, f (K D i)^l = 1) :
    SimpleQuotient D l →ₐ[k] B := by
  apply Ideal.Quotient.liftₐ _ f
  have le : simpleIdeal D l ≤ TwoSidedIdeal.ker f := by
    apply TwoSidedIdeal.span_le.mpr
    intro x hx
    apply (TwoSidedIdeal.mem_ker f).mpr
    change SimplePower D l x at hx
    cases hx <;> simp [e,a,t]
  exact fun x hx => (TwoSidedIdeal.mem_ker f).mp (le hx)

theorem powerLift_project {B : Type*} [Ring B] [Algebra k B] (f : U D →ₐ[k] B)
    (e : ∀ i, f (E D i)^l = 0) (a : ∀ i, f (F D i)^l = 0) (t : ∀ i, f (K D i)^l = 1)
    (x : U D) : powerLift D l f e a t (project D l x) = f x := rfl

variable {l} (q : kˣ)
namespace Oscillator
variable (ok : (q:k) ≠ (q:k)⁻¹)
local notation "A" => datum q ok

theorem shift_independent (hl : 0 < l) (hq : q ^ l = 1) :
    LinearIndependent k (fun m : ℕ => (project A l (E A 0 * E A 1)) ^ m) := by
  let f := lift A (genOp q) (relations q ok)
  have a (i) : f (E A i)^l = 0 := by simpa only [f,E,lift_gen] using (nilpotent q hl hq i).1
  have c (i) : f (F A i)^l = 0 := by simpa only [f,F,lift_gen] using (nilpotent q hl hq i).2
  have d (i) : f (K A i)^l = 1 := by simpa only [f,K,lift_gen] using toral q hq i
  let g := powerLift (B := Module.End k (Space k)) A l f a c d
  have u : g (project A l (E A 0 * E A 1)) = genOp q (.E 0) * genOp q (.E 1) := by
    rw [powerLift_project,map_mul,E,E]
    simp [f]
  apply LinearIndependent.of_comp g.toLinearMap
  simpa only [Function.comp_def,AlgHom.toLinearMap_apply,map_pow,u] using independent q ok

theorem admissible {l : ℕ} (hl : 2 < l) (hq : IsPrimitiveRoot q l) : (q:k) ≠ (q:k)⁻¹ := by
  intro e
  have t : q ^ 2 = 1 := by
    have h : q = q⁻¹ := Units.ext (by simpa using e)
    rw [sq]
    nth_rw 1 [h]
    rw [inv_mul_cancel]
  exact hl.not_ge (Nat.le_of_dvd (by decide) (hq.dvd_of_pow_eq_one 2 t))

/-- This holds in particular over ℂ at every prime l ≥ 5, where the
determinant 3 of A₂ is coprime to l. -/
theorem infinite (hl : 2 < l) (hq : IsPrimitiveRoot q l) :
    ¬ FiniteDimensional k (SimpleQuotient (datum q (admissible q hl hq)) l) := by
  intro h
  have := (shift_independent q (admissible q hl hq)
    (by omega : 0 < l) hq.pow_eq_one).finite
  exact not_finite ℕ

end Oscillator
end CatLib.QuantumGroup
