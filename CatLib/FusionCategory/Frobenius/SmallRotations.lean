/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:55:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslationMonodromy

/-! # Full turns of a cluster at small radii -/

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

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ}

open Shrinking Filter

variable {a : Ordered n} {A : Set (Fin n)}

theorem swivel_val (a : Ordered n) (A : Set (Fin n)) (u : ℂ) (i) :
    swivel a A 0 u i = if i ∈ A then u * a.val i else a.val i := by simp [swivel]

theorem swivel_small (h : Separated a A 0) {u : ℂ} (ne : u ≠ 0) (le : ‖u‖ ≤ 1) :
    Injective (swivel a A 0 u) := by
  have diff (i) (hi : i ∈ A) (j) (hj : j ∉ A) : u * a.val i ≠ a.val j := by
    have t := h i hi j hj
    simp only [sub_zero] at t
    exact ne_of_apply_ne norm ((show ‖u * a.val i‖ < ‖a.val j‖ by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) le).trans_lt t).ne)
  intro i j e
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp only [swivel_val,hi,hj,ite_true,ite_false] at e
  · exact a.2 (mul_left_cancel₀ ne e)
  · exact (diff _ hi _ hj e).elim
  · exact (diff _ hj _ hi e.symm).elim
  exact a.2 e

def spin (r : Radius) (t : I) := radial (fun v => circuit v) r t

theorem spin_ne (r t) : spin r t ≠ 0 := radial_ne (fun _ => circuit_ne_zero _) _ _

theorem spin_le (r t) : ‖spin r t‖ ≤ 1 := by
  rw [spin,radial,norm_mul,norm_circuit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos r.2.1]
  exact r.2.2

theorem spin_zero : Converges towards (fun j => spin (radius j)) 0 :=
  radial_limit (continuous_circuit.comp continuous_subtype_val)

def rotate (h : Separated a A 0) (r : Radius) (t : I) : Ordered n :=
  ⟨swivel a A 0 (spin r t),swivel_small h (spin_ne r t) (spin_le r t)⟩

theorem continuous_rotate (h : Separated a A 0) :
    Continuous (fun s : Radius × I => rotate h s.1 s.2) :=
  (continuous_swivel A continuous_const continuous_const
    ((Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul
      (continuous_circuit.comp continuous_snd.subtype_val))).subtype_mk _

theorem rotate_initial (h : Separated a A 0) (t) : rotate h initial t = turn h t := by
  apply Subtype.ext
  change swivel a A 0 (((1:ℝ):ℂ) * circuit t) = _
  simp only [Complex.ofReal_one,one_mul,turn_val]

theorem rotate_closed (h : Separated a A 0) (r) : rotate h r 1 = rotate h r 0 := by
  apply Subtype.ext
  simp [rotate,spin,radial]

def vanishing (A : Set (Fin n)) : Set (Form n) :=
  {b | ∃ e : Edge n, b = diff e ∧ e.val.1 ∈ A ∧ e.val.2 ∈ A}

theorem vanishing_iff (e : Edge n) : diff e ∈ vanishing A ↔ e.val.1 ∈ A ∧ e.val.2 ∈ A := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨f,w,h⟩
  exact (show e = f from Option.some.inj (Option.some.inj w)).symm ▸ h

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
