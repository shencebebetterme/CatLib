/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:40:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PathSamples

/-! # Generic directions for transverse circles -/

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

open MvPolynomial
variable {J : Type}

def Generic (v : Filter α) (d : α → J → ℂ) : Prop :=
  ∀ b : MvPolynomial J ℂ, b ≠ 0 → ∀ᶠ a in v, eval (d a) b ≠ 0

theorem generic_exists (d : α → J → ℂ)
    (sep : ∀ b : MvPolynomial J ℂ, b ≠ 0 → ∃ a, eval (d a) b ≠ 0) :
    ∃ U : Ultrafilter α, Generic (U : Filter α) d := by
  let P := {b : MvPolynomial J ℂ // b ≠ 0}
  have h (s : Finset P) : ∃ a, ∀ b ∈ s, eval (d a) b.val ≠ 0 := by
    obtain ⟨a,n⟩ := sep (∏ b ∈ s, b.val) (Finset.prod_ne_zero_iff.mpr fun b _ => b.2)
    rw [map_prod,Finset.prod_ne_zero_iff] at n
    exact ⟨a,n⟩
  choose a m using h
  obtain ⟨U,l⟩ := exists_ultrafilter_le (map a atTop)
  refine ⟨U,fun b n => Eventually.filter_mono l (eventually_map.mpr ?_)⟩
  filter_upwards [eventually_ge_atTop ({⟨b,n⟩} : Finset P)] with s t
  exact m s ⟨b,n⟩ (t (Finset.mem_singleton_self _))

def erase (i : J) (d : J → ℂ) (j : J) : ℂ := if j = i then 0 else d j

def remove (i : J) : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial J ℂ :=
  aeval fun j => if j = i then 0 else X j

theorem erase_eval (i : J) (d : J → ℂ) (b : MvPolynomial J ℂ) :
    eval (erase i d) b = eval d (remove i b) := by
  induction b using MvPolynomial.induction_on with
  | C c => simp [remove]
  | add b e u w => simp only [map_add,u,w]
  | mul_X b j h =>
    rw [map_mul,map_mul,map_mul,h,eval_X]
    by_cases e : j = i <;> simp [remove,erase,e]

theorem remove_dvd (i : J) (b : MvPolynomial J ℂ) : X i ∣ b - remove i b := by
  induction b using MvPolynomial.induction_on with
  | C c => simp [remove]
  | add b e u w =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add u w
  | mul_X b j h =>
    rw [map_mul]
    by_cases e : j = i
    · subst j
      simp [remove]
    rw [show remove i (X j) = X j by simp [remove,e],← sub_mul]
    exact dvd_mul_of_dvd_left h _

theorem Generic.erased {d : α → J → ℂ} (h : Generic v d) (i : J)
    {b : MvPolynomial J ℂ} (m : ¬ X i ∣ b) : ∀ᶠ a in v, eval (erase i (d a)) b ≠ 0 := by
  have n : remove i b ≠ 0 := fun e => m (by simpa [e] using remove_dvd i b)
  exact (h _ n).mono fun a t => by rw [erase_eval]; exact t

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
