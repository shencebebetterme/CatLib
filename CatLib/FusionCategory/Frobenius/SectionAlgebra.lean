/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:11:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompleteSpan
public import CatLib.FusionCategory.Frobenius.ProjectiveBounds

/-! # Multiplication and scalar extension for bounded lifts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {B R K k I : Type} [CommRing B] [CommRing R] [Field K] [Field k] [Algebra k K]
    {p : ℕ} {r : R →+* K} {e : B →+* R} {f : I → Rˣ} {U : I → Subring K}
    {T : I → I → Subring K} {H : ℕ → Set R} {x y : R} {m d : ℕ}

structure Coefficients (k : Type) [Field k] [Algebra k K] (A : Atlas p r f U T)
    (e : B →+* R) (H : ℕ → Set R) : Prop where
  lift : ∀ c : k, ∃ b, r (e b) = algebraMap k K c
  constant : ∀ b, e b ∈ A.Section 0
  scalar : ∀ b, e b ∈ H 0
  coord : ∀ i, (f i).val ∈ H 1
  zero : ∀ d, 0 ∈ H d
  add : ∀ {x y d}, x ∈ H d → y ∈ H d → x+y ∈ H d
  mul : ∀ {x y d m}, x ∈ H d → y ∈ H m → x*y ∈ H (d+m)

namespace Atlas

variable (A : Atlas p r f U T)

theorem zero (d : ℕ) : (0:R) ∈ A.Section d := fun i => by simp [scale]

theorem add (h : x ∈ A.Section d) (g : y ∈ A.Section d) : x+y ∈ A.Section d := by
  intro i
  rw [scale,mul_add]
  exact (A.chart i).regular.add_mem (h i) (g i)

theorem sub (h : x ∈ A.Section d) (g : y ∈ A.Section d) : x-y ∈ A.Section d := by
  intro i
  rw [scale,mul_sub]
  exact (A.chart i).regular.sub_mem (h i) (g i)

theorem mul (h : x ∈ A.Section d) (g : y ∈ A.Section m) : x*y ∈ A.Section (d+m) := by
  intro i
  rw [scale,pow_add,mul_mul_mul_comm]
  exact (A.chart i).regular.mul_mem (h i) (g i)

theorem scalar (h : x ∈ A.Section 0) (g : y ∈ A.Section d) : x*y ∈ A.Section d := by
  simpa only [zero_add] using A.mul h g

theorem reduce (h : x ∈ A.Section d) : Bounded (weights r f) U d (r x) := by
  intro i
  rw [weights,← scale_mod]
  exact (A.chart i).reduce ((A.chart i).all_iff.mp (h i) 1)

theorem drop [Fact p.Prime] [CharP K p] [CharZero R] [IsDomain R]
    (h : (p:R)*x ∈ A.Section d) : x ∈ A.Section d := by
  intro i
  rw [(A.chart i).all_iff]
  intro n
  apply (A.chart i).drop
  rw [scale,mul_left_comm]
  exact (A.chart i).all_iff.mp (h i) (n+1)

end Atlas

namespace Coefficients
variable {A : Atlas p r f U T} (C : Coefficients k A e H)
include C

theorem smul (b : B) (hx : x ∈ H d) : e b * x ∈ H d := by
  simpa only [zero_add] using C.mul (C.scalar b) hx

theorem form {z : K} (h : z ∈ forms k (weights r f) d) :
    ∃ x ∈ H d, x ∈ A.Section d ∧ r x = z := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    obtain ⟨b,hb⟩ := C.lift c
    exact ⟨_,C.scalar b,C.constant b,hb⟩
  | add _ _ _ _ _ h g =>
    obtain ⟨x,s,a,rfl⟩ := h
    obtain ⟨y,t,b,rfl⟩ := g
    exact ⟨_,C.add s t,A.add a b,map_add r x y⟩
  | mem_mul y hy d x _ h =>
    obtain ⟨z,sz,az,rfl⟩ := h
    have step : ∃ x ∈ H 1, x ∈ A.Section 1 ∧ r x = y := by
      induction hy using Submodule.span_induction with
      | mem _ u =>
        obtain ⟨i,rfl⟩ := u
        exact ⟨_,C.coord i,fun j => by rw [scale,pow_one]; exact A.ratio j i,rfl⟩
      | zero => exact ⟨_,C.zero 1,A.zero _,map_zero r⟩
      | add _ _ _ _ a b =>
        obtain ⟨u,s,h,rfl⟩ := a
        obtain ⟨v,t,g,rfl⟩ := b
        exact ⟨_,C.add s t,A.add h g,map_add r u v⟩
      | smul c _ _ a =>
        obtain ⟨u,s,h,rfl⟩ := a
        obtain ⟨b,hb⟩ := C.lift c
        exact ⟨_,C.smul b s,A.scalar (C.constant b) h,by rw [map_mul,hb,Algebra.smul_def]⟩
    obtain ⟨u,s,h,rfl⟩ := step
    exact ⟨_,by rw [Nat.succ_eq_add_one,Nat.add_comm]; exact C.mul s sz,by rw [Nat.succ_eq_add_one,Nat.add_comm]; exact A.mul h az,map_mul r u z⟩

end Coefficients

end CatLib.Frobenius.External.Companion.Specialization
