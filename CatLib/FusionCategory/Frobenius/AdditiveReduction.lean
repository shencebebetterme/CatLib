/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:44:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicCup
import Mathlib.Algebra.Module.ZMod

/-! # Additive reduction at an ℓ-adic place

Project the residue field onto its prime field as a vector space.
The projection need only preserve products by integers. In particular
we do not need to choose a finite field of definition.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Filter Topology IsUltrametricDist

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

structure Reduction (κ : ℂ ≃+* PadicAlgCl ℓ) where
  val : ℂ → ZMod ℓ
  one : val 1 = 1
  add : ∀ {a b}, ‖κ a‖ ≤ 1 → ‖κ b‖ ≤ 1 → val (a+b) = val a + val b
  small : ∀ {a}, ‖κ a‖ < 1 → val a = 0

private theorem split_additive {G : Type} [AddCommGroup G] [Module (ZMod ℓ) G]
    {e : G} (ne : e ≠ 0) : ∃ f : G →+ ZMod ℓ, f e = 1 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod ℓ) ne
  exact ⟨f.toAddMonoidHom,hf⟩

private theorem split_quotient {G : Type} [AddCommGroup G] (m : AddSubgroup G)
    (k : ∀ x, ℓ • x ∈ m) {e : G} (ne : QuotientAddGroup.mk' m e ≠ 0) :
    ∃ f : (G ⧸ m) →+ ZMod ℓ, f (QuotientAddGroup.mk' m e) = 1 := by
  let modZ : Module (ZMod ℓ) (G ⧸ m) := QuotientAddGroup.zmodModule k
  exact @split_additive ℓ _ (G ⧸ m) _ modZ _ ne

theorem exists_reduction (κ : ℂ ≃+* PadicAlgCl ℓ) : Nonempty (Reduction κ) := by
  classical
  let O : AddSubgroup ℂ := {
    carrier := {x | ‖κ x‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun {x y} h k => by
      change ‖κ (x+y)‖ ≤ 1
      rw [map_add]
      exact (norm_add_le_max _ _).trans (max_le h k)
    neg_mem' := fun {x} h => by simpa using h }
  let m : AddSubgroup O := {
    carrier := {x | ‖κ x.val‖ < 1}
    zero_mem' := by simp
    add_mem' := fun {x y} h k => by
      change ‖κ (x.val+y.val)‖ < 1
      rw [map_add]
      exact (norm_add_le_max _ _).trans_lt (max_lt h k)
    neg_mem' := fun {x} h => by simpa using h }
  have killed (x : O) : ℓ • x ∈ m := by
    change ‖κ (ℓ • x.val)‖ < 1
    rw [nsmul_eq_mul,map_mul,map_natCast,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) x.property).trans_lt (ell_norm _)
  let π := QuotientAddGroup.mk' m
  let e : O := ⟨1,by simp [O]⟩
  have ne : π e ≠ 0 := by
    intro h
    have he : ‖κ 1‖ < 1 := (QuotientAddGroup.eq_zero_iff e).mp h
    simp at he
  obtain ⟨f,hf⟩ := split_quotient m killed ne
  let R (a : ℂ) := if h : a ∈ O then f (π ⟨a,h⟩) else 0
  have eq (a : ℂ) (h : a ∈ O) : R a = f (π ⟨a,h⟩) := by simp only [R,dite_eq_left h]
  refine ⟨⟨R,(eq 1 e.property).trans hf,?_,?_⟩⟩
  · intro a b x y
    have u : a ∈ O := x
    have v : b ∈ O := y
    rw [eq _ u,eq _ v,eq _ (O.add_mem u v),← map_add,← map_add]
    rfl
  intro a ha
  have u : a ∈ O := ha.le
  rw [eq _ u,(show π ⟨a,u⟩ = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha),map_zero]

namespace Reduction

variable (R : Reduction κ)

theorem zero : R.val 0 = 0 := R.small (by simp)

theorem close {a b : ℂ} (hb : ‖κ b‖ ≤ 1) (h : ‖κ (a-b)‖ < 1) : R.val a = R.val b := by
  calc
    _ = R.val (a-b+b) := by rw [sub_add_cancel]
    _ = _ := by rw [R.add h.le hb,R.small h,zero_add]

theorem lc {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (c : Continuous fun x => κ (f x)) (h : ∀ x, ‖κ (f x)‖ ≤ 1) :
    IsLocallyConstant fun x => R.val (f x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [c.continuousAt.eventually (Metric.ball_mem_nhds (κ (f x)) zero_lt_one)]
    with y hy
  apply R.close (h x)
  rwa [map_sub,← dist_eq_norm]

theorem nsmul {a : ℂ} (ha : ‖κ a‖ ≤ 1) (n : ℕ) :
    R.val (n • a) = n * R.val a := by
  induction n with
  | zero => simp [R.zero]
  | succ n ih =>
    have b : ‖κ (n • a)‖ ≤ 1 := by
      rw [nsmul_eq_mul,map_mul,map_natCast,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)).trans ha
    rw [succ_nsmul,R.add b ha,ih,Nat.cast_succ,add_mul,one_mul]

end Reduction

end CatLib.Frobenius.External.Companion
