/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:44:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalOpen
public import CatLib.FusionCategory.Frobenius.ConfigurationLocus
public import CatLib.FusionCategory.Frobenius.ShrinkingReduction

/-! # Ratios along a simple collision -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Shrinking Filter Topology
open scoped unitInterval

variable {α : Type} {u : Ultrafilter α} {V : ValuationSubring ℂ}
    {z : α → I → Space n} {Z : Set (Form n)}

def Priority (Z : Set (Form n)) (i : Choice (Form n)) : Prop :=
  ∀ (s : Block (Form n)) (b : Form n), b ∈ s.val → b ∈ Z → (i s).val ∈ Z

theorem priority (Z : Set (Form n)) : ∃ i, Priority Z i := by
  have h (s : Block (Form n)) : ∃ b : s.val, ∀ d ∈ s.val, d ∈ Z → b.val ∈ Z := by
    by_cases e : ∃ d ∈ s.val, d ∈ Z
    · obtain ⟨d,m,t⟩ := e
      exact ⟨⟨_,m⟩,fun _ _ _ => t⟩
    exact ⟨anyChoice _ s,fun d m t => (e ⟨_,m,t⟩).elim⟩
  exact Classical.axiomOfChoice h

/-- The forms indexed by Z vanish to order one. After taking out the
common factor each leading coefficient reduces to a nonzero element. -/
structure Direction (u : Ultrafilter α) (V : ValuationSubring ℂ) (z : α → I → Space n)
    (Z : Set (Form n)) : Prop where
  factor : ∃ w : α → I → ℂ, (∀ l t, w l t ≠ 0) ∧ Converges u w 0 ∧
    ∀ b : Form n, ∃ c : ℂ, c ≠ 0 ∧ c ∈ V ∧ c⁻¹ ∈ V ∧
      Converges u (fun l t => form (z l t).val b / (if b ∈ Z then w l t else 1)) c

theorem Direction.ratio (h : Direction u V z Z) (a b : Form n) (order : b ∈ Z → a ∈ Z) :
    ∃ r ∈ V, Converges u (fun l t => form (z l t).val a / form (z l t).val b) r := by
  obtain ⟨w,nz,c,all⟩ := h.factor
  obtain ⟨x,_,mem,_,a'⟩ := all a
  obtain ⟨y,ne,_,inv,b'⟩ := all b
  have m : x / y ∈ V := by rw [div_eq_mul_inv]; exact V.toSubring.mul_mem mem inv
  by_cases hb : b ∈ Z
  · refine ⟨_,m,fun s => ?_⟩
    have t := (a' s).div (b' s) ne
    exact t.congr' (Eventually.of_forall fun i => by
      simp only [Pi.div_apply,hb,order hb,ite_true,div_div_div_cancel_right₀ (nz _ _)])
  by_cases ha : a ∈ Z
  · refine ⟨0,V.zero_mem,fun s => ?_⟩
    have t := ((a' s).div (b' s) ne).mul (c s)
    rw [mul_zero] at t
    exact t.congr' (Eventually.of_forall fun i => by
      simp only [Pi.div_apply,ha,hb,ite_true,ite_false,div_one]
      rw [div_right_comm,div_mul_cancel₀ _ (nz _ _)])
  exact ⟨_,m,fun s => ((a' s).div (b' s) ne).congr' (Eventually.of_forall fun i => by
    simp only [Pi.div_apply,ha,hb,ite_false,div_one])⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
