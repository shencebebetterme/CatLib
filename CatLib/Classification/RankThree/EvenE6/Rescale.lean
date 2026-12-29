/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:03:22 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Scalars
public import CatLib.FusionCategory.FusionMultiplicity.VertexScale

/-! # Scalar vertex gauges for even E₆

The first rescaling normalizes three scalar blocks. A residual simultaneous
scaling of the two simple outputs of the square can later be used to
normalize the first off-diagonal entry into the repeated channel.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev Gauge := rules.VertexGauge ℂ

namespace Gauge

def weight (u v w t : ℂˣ) (a b c : Label) : ℂˣ :=
  if (a,b,c) = (1,1,0) then u
  else if (a,b,c) = (2,1,2) then v
  else if (a,b,c) = (2,2,0) then w
  else if (a,b,c) = (2,2,1) then t
  else 1

private theorem effect (R : Solution) (u v w t : ℂˣ) :
    let s := coordinates R
    let p := coordinates (rules.scalarGauge (weight u v w t) • R)
    p.yyx = ↑u * s.yyx ∧ p.xyx₀ = ↑v * s.xyx₀ ∧
    p.xxy₀ * (↑v * ↑w) = (↑t * ↑u) * s.xxy₀ := by
  let f := weight u v w t
  let p := coordinates (rules.scalarGauge f • R)
  let s := coordinates R
  have a : p.yyx * (1 * 1) = (↑u * 1) * s.yyx :=
    R.scalarGauge_entry f 1 1 2 2 (0,0,0) (2,0,0)
  have b : p.xyx₀ * (1 * ↑w) = (↑v * ↑w) * s.xyx₀ :=
    R.scalarGauge_entry f 2 1 2 0 (2,0,0) (2,0,0)
  have c : p.xxy₀ * (↑v * ↑w) = (↑t * ↑u) * s.xxy₀ :=
    R.scalarGauge_entry f 2 2 1 0 (1,0,0) (2,0,0)
  refine ⟨by simpa using a,?_,c⟩
  apply mul_right_cancel₀ w.ne_zero
  rw [one_mul] at b
  exact b.trans (mul_right_comm _ _ _)

theorem exists_base (R : Solution) : ∃ u : Gauge, (coordinates (u • R)).Base := by
  obtain ⟨hb,he,hl⟩ := (Coordinates.pentagon R).nonzero
  let b := Units.mk0 _ hb
  let e := Units.mk0 _ he
  let l := Units.mk0 _ hl
  refine ⟨rules.scalarGauge (weight b⁻¹ e⁻¹ (l*e*b⁻¹) 1),?_⟩
  obtain ⟨j,k,r⟩ := effect R b⁻¹ e⁻¹ (l*e*b⁻¹) 1
  refine ⟨j.trans b.inv_val,k.trans e.inv_val,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero e⁻¹.ne_zero (l * e * b⁻¹).ne_zero)
  rw [r,one_mul,Units.val_one,one_mul,Units.val_mul,Units.val_mul]
  change _ * l.val = _
  rw [← mul_assoc,mul_left_comm,show (↑e⁻¹ : ℂ) * ↑e = 1 from e.inv_val,mul_one,mul_comm]

/-- Rescale the two multiplicity-one outputs of `x ⊗ x` in tandem. -/
def residual (w : ℂˣ) : Gauge := rules.scalarGauge (weight 1 1 w w)

theorem residual_base (R : Solution) (w : ℂˣ) (h : (coordinates R).Base) :
    (coordinates (residual w • R)).Base := by
  obtain ⟨a,b,c⟩ := effect R 1 1 w w
  refine ⟨by simpa [residual,h.yyx] using a,by simpa [residual,h.xyx₀] using b,?_⟩
  apply mul_right_cancel₀ w.ne_zero
  simpa [residual,h.xxy₀] using c

theorem residual_entry (R : Solution) (w : ℂˣ) :
    (coordinates (residual w • R)).M 0 2 = w.val * (coordinates R).M 0 2 := by
  have e : (coordinates (residual w • R)).M 0 2 * (1 * 1) =
      (↑w * 1) * (coordinates R).M 0 2 :=
    R.scalarGauge_entry (weight 1 1 w w) 2 2 2 2 (path 0) (path 2)
  simpa using e

theorem residual_A (R : Solution) (w : ℂˣ) :
    (coordinates (residual w • R)).A = (coordinates R).A := by
  ext i j
  have a : (coordinates (residual w • R)).A i j * (1 * 1) =
      (1 * 1) * (coordinates R).A i j := by
    have b := R.scalarGauge_entry (weight 1 1 w w) 2 1 2 2 (2,0,i) (2,0,j)
    fin_cases i <;> fin_cases j <;> exact b
  simpa using a

theorem residual_F (R : Solution) (w : ℂˣ) :
    (coordinates (residual w • R)).F = (coordinates R).F := by
  ext i j
  have a : (coordinates (residual w • R)).F i j * (1 * 1) =
      (1 * 1) * (coordinates R).F i j := by
    have b := R.scalarGauge_entry (weight 1 1 w w) 1 2 2 2 (2,0,i) (2,j,0)
    fin_cases i <;> fin_cases j <;> exact b
  simpa using a

end Gauge
end CatLib.EvenE6
