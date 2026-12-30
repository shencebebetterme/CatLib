/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:40:39 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Rotation

/-!
# Turning a separated cluster

Adapted from constantterm/gln, commit 9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/ProfiniteCompletion/Part09.lean
(Apache-2.0, see LICENSES/gln). We use CatLib's ordered configuration space,
allow an arbitrary complex multiplier, and package a full turn as a based path.
-/

@[expose] public section
noncomputable section
open Function Real
open scoped unitInterval
namespace CatLib.PlaneConfiguration

variable {n : ℕ} {a : Ordered n} {A : Set (Fin n)} {c : ℂ}

/-- A circle centered at c can separate A from the remaining points. -/
def Separated (a : Ordered n) (A : Set (Fin n)) (c : ℂ) : Prop :=
  ∀ i ∈ A, ∀ j ∉ A, ‖a.val i - c‖ < ‖a.val j - c‖

open Classical in
def swivel (a : Ordered n) (A : Set (Fin n)) (c u : ℂ) (i : Fin n) : ℂ :=
  if i ∈ A then c + u * (a.val i - c) else a.val i

theorem swivel_of_mem (u : ℂ) {i : Fin n} (hi : i ∈ A) :
    swivel a A c u i = c + u * (a.val i - c) := by simp [swivel,hi]

theorem swivel_of_notMem (u : ℂ) {i : Fin n} (hi : i ∉ A) :
    swivel a A c u i = a.val i := by simp [swivel,hi]

@[simp] theorem swivel_one : swivel a A c 1 = a.val := by
  funext i
  simp [swivel]

theorem continuous_swivel {X : Type*} [TopologicalSpace X] {f : X → Ordered n} {z g : X → ℂ}
    (A : Set (Fin n)) (hf : Continuous f) (hz : Continuous z) (hg : Continuous g) :
    Continuous fun x => swivel (f x) A (z x) (g x) := by
  apply continuous_pi
  intro i
  have hi : Continuous fun x => (f x).val i := (continuous_apply i).comp hf.subtype_val
  by_cases h : i ∈ A
  · simpa only [swivel,h,ite_true] using! hz.add (hg.mul (hi.sub hz))
  · simpa only [swivel,h,ite_false] using hi

theorem Separated.injective (h : Separated a A c) {u : ℂ} (hu : ‖u‖ = 1) :
    Injective (swivel a A c u) := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have diff (i) (hi : i ∈ A) (j) (hj : j ∉ A) : c + u * (a.val i - c) ≠ a.val j := by
    intro e
    have := h i hi j hj
    rw [← e] at this
    simp [hu] at this
  intro i j e
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp only [swivel,hi,hj,ite_true,ite_false] at e
  · exact a.property (by simpa [hne] using e)
  · exact (diff i hi j hj e).elim
  · exact (diff j hj i hi e.symm).elim
  · exact a.property e

/-- One positive circuit of the unit circle. -/
def circuit (t : ℝ) : ℂ := Complex.exp (↑(2 * π * t) * Complex.I)

@[fun_prop] theorem continuous_circuit : Continuous circuit := by unfold circuit; fun_prop

@[simp] theorem circuit_zero : circuit 0 = 1 := by simp [circuit]
@[simp] theorem circuit_one : circuit 1 = 1 := by simp [circuit]
@[simp] theorem norm_circuit (t : ℝ) : ‖circuit t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem circuit_ne_zero (t : ℝ) : circuit t ≠ 0 := Complex.exp_ne_zero _

def turn (h : Separated a A c) : Path a a where
  toFun t := ⟨swivel a A c (circuit t), h.injective (norm_circuit t)⟩
  continuous_toFun := (continuous_swivel A continuous_const continuous_const
    (continuous_circuit.comp continuous_subtype_val)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem turn_val (h : Separated a A c) (t : I) :
    (turn h t).val = swivel a A c (circuit t) := rfl

end CatLib.PlaneConfiguration
