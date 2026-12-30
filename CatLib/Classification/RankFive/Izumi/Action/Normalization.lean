/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:21:43 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Faces
public import CatLib.FusionCategory.Frobenius.ScaleStabilizer

/-! # Fixing the scalar ambiguity of the four simple-line isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Frobenius

abbrev Scales := LineScales (rules .six) ℂ

/-- Normalize the three left actions and the evaluation in the vacuum channel. -/
structure Normalized (u : Gauge) : Prop where
  left : ∀ g : Label, g ≠ 3 → scalar u g 3 3 = 1
  loop : scalar u 3 3 0 = 1

theorem vertex_rescale (s : Scales) (u : Gauge) (a b c : Label) (i j : Fin 6)
    (h : i.val < rule .six a b c) :
    vertex (s.gauge * u) a b c i j = (s.ratio a b c : ℂ) * vertex u a b c i j := by
  have p : (rules .six).allows a b c i := by
    change decide (i.val < rule .six a b c) = true
    exact decide_eq_true h
  unfold vertex
  rw [map_mul,Units.val_mul,Matrix.mul_apply]
  simp [s.active a b c i _ p]

theorem normalize (u : Gauge) : ∃ s : Scales, Normalized (s.gauge * u) := by
  have ne : scalar u 3 3 0 ≠ 0 := scalar_ne _ (by decide)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (scalar u 3 3 0)⁻¹ (show 0 < 2 by decide)
  have nr : r ≠ 0 := fun e => (inv_ne_zero ne) (by rw [← hr,e]; norm_num)
  let z (a : Label) : ℂˣ :=
    if h : a = 3 then Units.mk0 r nr
    else (Units.mk0 (scalar u a 3 3) (scalar_ne _ (thin_left h 3 3)))⁻¹
  have zero : z 0 = 1 := by
    apply Units.ext
    simp [z]
  let s : Scales := ⟨z,zero⟩
  refine ⟨s,fun g hg => ?_,?_⟩
  · rw [scalar,vertex_rescale s u g 3 3 0 0 (by simp [rule,small hg])]
    have e : s.ratio g 3 3 = z g := by rw [LineScales.ratio,mul_div_cancel_right]
    rw [e,← scalar]
    simp [z,hg,scalar_ne u (thin_left hg 3 3)]
  · rw [scalar,vertex_rescale s u 3 3 0 0 0 (by decide),← scalar]
    have e : (s.ratio 3 3 0 : ℂ) = r^2 := by
      change (↑(z 3 * z 3 / z 0) : ℂ) = _
      rw [zero,div_one,Units.val_mul]
      simp [z,pow_two]
    rw [e,hr,inv_mul_cancel₀ ne]

theorem Fixes.rescale {u : Gauge} (h : Fixes u) (s : Scales) : Fixes (s.gauge * u) := by
  unfold Fixes at *
  rw [mul_smul,h,s.recoupling]

end CatLib.IzumiXu.Action
