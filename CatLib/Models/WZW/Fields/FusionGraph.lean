/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:01:04 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionSupport

/-! # Symmetries of generating fusion graphs preserve quantum dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "D" => t.charge k
local notation "N" => t.verlinde k

theorem mult_qdim (v a : Weight t k) :
    ∑ b, (mult v a b : ℝ) * b.qdim = v.qdim * a.qdim := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mult_cast,verlinde_qdim]

def Generating (v : Weight t k) : Prop :=
  ∀ P : Weight t k → Prop, P O → (∀ a b, mult v a b ≠ 0 → P a → P b) → ∀ a, P a

theorem Generating.diagonal {v : Weight t k} (hv : Generating v)
    {S : Weight t k → Prop} (s : FusionClosed S) (q : Diagonal S v) :
    ∀ a, Diagonal S a :=
  hv _ s.adjoint.vacuum fun _ _ m => s.adjoint.mul m q

/-- A positive eigenfunction on the reverse graph is proportional to quantum
dimension. A maximal ratio propagates back to the vacuum. -/
theorem Generating.proportional {v : Weight t k} (hv : Generating v)
    (g : Weight t k → ℝ)
    (e : ∀ a, ∑ b, (mult v b a : ℝ) * g b = v.qdim * g a) :
    ∀ a, g a ≤ g O * a.qdim := by
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun a => g a / a.qdim)
    ⟨O,mem_univ _⟩
  let r := g m / m.qdim
  have le (a) : g a ≤ r * a.qdim := (div_le_iff₀ a.qdim_pos).mp (hm a (mem_univ _))
  suffices h : ∀ a, g a = r * a.qdim → g O = r by
    rw [h m (div_mul_cancel₀ _ m.qdim_pos.ne').symm]
    exact le
  refine hv _ (by simp) ?_
  intro a b n ih hb
  apply ih
  by_contra l
  have lt : ∑ x, (mult v x b : ℝ) * g x < ∑ x, (mult v x b : ℝ) * (r * x.qdim) := by
    apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le _) (by positivity))
    exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left ((le a).lt_of_ne l)
      (by exact_mod_cast Nat.pos_of_ne_zero n)⟩
  rw [e,hb] at lt
  apply lt.ne
  calc
    _ = r * ((D v).qdim * b.qdim) := by rw [qdim_charge]; ring
    _ = _ := by
      rw [← mult_qdim,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mult_reciprocity,charge_charge]
      ring

theorem Generating.symmetry {v : Weight t k} (hv : Generating v)
    (f : Equiv.Perm (Weight t k)) (h : ∀ a b, mult v (f a) (f b) = mult v a b) :
    ∀ a, (f a).qdim = a.qdim := by
  have le := hv.proportional (fun a => (f a).qdim) (fun a => by
    rw [← qdim_charge t k v,← mult_qdim]
    exact Fintype.sum_equiv f _ _ fun b => by rw [
      mult_reciprocity (D v) (f a),charge_charge,h])
  have eq (a) : (f a).qdim = (f O).qdim * a.qdim := by
    suffices h' : ∀ b, (f b).qdim = (f O).qdim * b.qdim from h' a
    refine hv _ (by simp) ?_
    intro x y n ih
    by_contra l
    have lt : ∑ b, (mult v x b : ℝ) * (f b).qdim <
        ∑ b, (mult v x b : ℝ) * ((f O).qdim * b.qdim) := by
      apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le _) (by positivity))
      exact ⟨y,mem_univ _,mul_lt_mul_of_pos_left ((le y).lt_of_ne l)
        (by exact_mod_cast Nat.pos_of_ne_zero n)⟩
    apply lt.ne
    calc
      _ = ∑ b, (mult v (f x) b : ℝ) * b.qdim :=
        Fintype.sum_equiv f _ _ fun b => by rw [h]
      _ = (f O).qdim * (v.qdim * x.qdim) := by rw [mult_qdim,ih]; ring
      _ = _ := by rw [← mult_qdim v x,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have s := Equiv.sum_comp f (fun a => a.qdim)
  replace s := (sum_congr (s₁ := univ) rfl (fun a _ => (eq a).symm)).trans s
  rw [← mul_sum] at s
  have u := mul_right_cancel₀ (sum_pos (s := univ) (fun a _ => a.qdim_pos)
    ⟨O,mem_univ _⟩).ne' (s.trans (one_mul _).symm)
  intro a
  rw [eq a,u,one_mul]

end CatLib.WZW
