/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:57:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LoopValuation
public import CatLib.Topology.LogChange

/-! # Winding numbers and integral orders on a finite cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}
variable {G N : Type} [Group G] [Field N] {ρ : G →* RingAut N}
    {U : Ultrafilter α} {W : ValuationSubring N}
    {φ : N →+* Samples (U : Filter α) u} {x : N}

open scoped Real

def phase : ℂ := 2 * Real.pi * Complex.I

theorem phase_ne : phase ≠ 0 := by
  unfold phase
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def Winding (x : C(I,ℂ)) (m : ℕ) : Prop :=
  (∀ t, x t ≠ 0) ∧ x 0 = x 1 ∧ Complex.logChange x = m * phase

theorem log_power {x : C(I,ℂ)} (h : ∀ t, x t ≠ 0) (n : ℕ) :
    Complex.logChange (x^n : C(I,ℂ)) = (n:ℂ) * Complex.logChange x := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Complex.logChange_const one_ne_zero
  | succ n ih =>
    rw [pow_succ,show ⇑(x^n*x) = fun t => (x^n : C(I,ℂ)) t * x t from rfl,
      Complex.logChange_mul (x^n : C(I,ℂ)).continuous
        (fun t => by simpa using pow_ne_zero n (h t)) x.continuous h,ih]
    simp only [Nat.cast_succ,add_mul,one_mul]

theorem winding_divides {x t b : C(I,ℂ)} {d k m : ℕ} (pos : d ≠ 0)
    (turn : Winding t m) (loop : x 0 = x 1) (e : b * t^k = x^d)
    {a : ℂ} (close : ∀ s, ‖b s - a‖ < ‖a‖) : d ∣ k*m := by
  have nz (s) : b s ≠ 0 := fun h => by
    have q := close s
    rw [h,zero_sub,norm_neg] at q
    exact lt_irrefl _ q
  have v (s) : b s * (t s)^k = (x s)^d := by
    simpa only [ContinuousMap.mul_apply,ContinuousMap.pow_apply] using DFunLike.congr_fun e s
  have z (s) : x s ≠ 0 := fun h => mul_ne_zero (nz s) (pow_ne_zero k (turn.1 s))
    (by rw [v,h,zero_pow pos])
  have l : b 0 = b 1 := by
    apply mul_right_cancel₀ (pow_ne_zero k (turn.1 0))
    rw [v,loop,turn.2.1,v]
  have h := congrArg (fun w : C(I,ℂ) => Complex.logChange w) e
  change Complex.logChange (fun s => b s * (t^k : C(I,ℂ)) s) = Complex.logChange (x^d : C(I,ℂ)) at h
  rw [Complex.logChange_mul b.continuous nz (t^k : C(I,ℂ)).continuous
      (fun s => by simpa using pow_ne_zero k (turn.1 s)),
    Complex.logChange_eq_zero_of_norm_sub_lt b.continuous close l,zero_add,
    log_power turn.1,turn.2.2,log_power z] at h
  obtain ⟨u,w⟩ := Complex.exists_int_logChange x.continuous z loop
  rw [w,← mul_assoc,← mul_assoc] at h
  have eq : (k:ℤ) * m = (d:ℤ) * u := by
    exact_mod_cast (mul_right_cancel₀ phase_ne h : (k:ℂ) * m = (d:ℂ) * u)
  exact Int.natCast_dvd_natCast.mp ⟨u,by rw [Nat.cast_mul]; exact eq⟩

def Every (p : C(I,ℂ) → Prop) (x : Samples v u) : Prop :=
  Germ.LiftPred (fun y => Germ.LiftPred p y) x

def Loop (x : Samples v u) := Every (fun b => b 0 = b 1) x
def Winds (x : Samples v u) (m : ℕ) := Every (fun b => Winding b m) x

theorem inner_divides {x t b : Curves u} {d k m : ℕ} (pos : d ≠ 0)
    (turn : Germ.LiftPred (fun a => Winding a m) t)
    (loop : Germ.LiftPred (fun a : C(I,ℂ) => a 0 = a 1) x)
    (e : b * t^k = x^d) (s : ∃ a ≠ (0:ℂ), HasLimit b a) : d ∣ k*m := by
  obtain ⟨x,rfl⟩ := germ_surj _ x
  obtain ⟨t,rfl⟩ := germ_surj _ t
  obtain ⟨a,n,b,rfl,c⟩ := s
  have ev : ∀ᶠ i in (u : Filter β), b i * t i^k = x i^d := Germ.coe_eq.mp e
  have l : ∀ᶠ i in (u : Filter β), ∀ s, ‖b i s - a‖ < ‖a‖ :=
    uniform c (s := {z | ‖z-a‖ < ‖a‖}) (by
      simpa [Metric.ball,dist_eq_norm] using Metric.ball_mem_nhds a (norm_pos_iff.mpr n))
  obtain ⟨i,h,g,q,p⟩ := ((Germ.liftPred_coe.mp turn).and
    ((Germ.liftPred_coe.mp loop).and (ev.and l))).exists
  exact winding_divides pos h g q p

theorem divides [v.NeBot] {x t b : Samples v u} {d k m : ℕ} (pos : d ≠ 0)
    (turn : Winds t m) (loop : Loop x)
    (e : b * t^k = x^d) (s : Leading b) : d ∣ k*m := by
  obtain ⟨x,rfl⟩ := germ_surj _ x
  obtain ⟨t,rfl⟩ := germ_surj _ t
  obtain ⟨b,rfl⟩ := germ_surj _ b
  have ev : ∀ᶠ i in v, b i * t i^k = x i^d := Germ.coe_eq.mp e
  obtain ⟨i,h,g,q,p⟩ := ((Germ.liftPred_coe.mp turn).and
    ((Germ.liftPred_coe.mp loop).and (ev.and (Germ.liftPred_coe.mp s)))).exists
  exact inner_divides pos h g q p

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
