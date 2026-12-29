/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:57:02 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Pentagon

/-! # The scalar normalization for even E₆

There are three freely chosen scalar coordinates. Their normalization
forces all other scalar entries up to one common sign. Nonvanishing of
the vacuum entry is used only in one cancellation.
-/

@[expose] public section
namespace CatLib.EvenE6.Coordinates
set_option maxHeartbeats 1100000

variable {s : Coordinates}

/-- The three coordinates to be fixed by a scalar vertex gauge. -/
structure Base (s : Coordinates) : Prop where
  yyx : s.yyx = 1
  xyx₀ : s.xyx₀ = 1
  xxy₀ : s.xxy₀ = 1

/-- After scalar normalization only the sign `yxy` remains. -/
structure Scalars (s : Coordinates) : Prop extends Base s where
  yyy : s.yyy = 1
  xyy : s.xyy = 1
  xxy₁ : s.xxy₁ = 1
  yxx₀ : s.yxx₀ = 1
  yxx₁ : s.yxx₁ = 1
  xyx₁ : s.xyx₁ = s.yxy
  sq : s.yxy ^ 2 = 1

variable (P : s.Pentagon)
include P

private theorem products :
    s.yyx * s.yxx₀ * s.yxx₁ = 1 ∧ s.xxy₁ * s.xxy₀ * s.xyy = 1 ∧
    s.xyy * s.yyx = s.xyx₀ * s.xyx₀ := by
  have u : s.yyx * s.yxx₀ * s.yxx₁ + 0 = 1 * 1 * 1 + 0 :=
    P 1 1 2 2 0 0 2 0 1 0 0 0 0 0 0
  have v : s.xxy₁ * s.xxy₀ * s.xyy + 0 = 1 * 1 * 1 + 0 :=
    P 2 2 1 1 0 0 1 0 2 0 0 0 0 0 0
  have w : s.xyy * 1 * s.yyx + 0 = s.xyx₀ * s.xyx₀ * 1 + 0 :=
    P 2 1 1 2 0 2 2 2 2 0 0 0 0 0 0
  simpa using And.intro u (And.intro v w)

theorem Pentagon.nonzero : s.yyx ≠ 0 ∧ s.xyx₀ ≠ 0 ∧ s.xxy₀ ≠ 0 := by
  obtain ⟨p,q,r⟩ := products P
  have b : s.yyx ≠ 0 := by rintro h; simp [h] at p
  have d : s.xyy ≠ 0 := by rintro h; simp [h] at q
  refine ⟨b,?_,?_⟩
  · rintro h
    exact mul_ne_zero d b (by rw [r,h,zero_mul])
  · rintro h
    simp [h] at q

theorem Pentagon.scalars (h : s.Base) (nz : s.M 0 0 ≠ 0) : s.Scalars := by
  obtain ⟨p,q,r⟩ := products P
  have a : s.yyy * 1 * s.yyx + 0 = 1 * s.yyx * 1 + 0 :=
    P 1 1 1 2 2 0 1 2 2 0 0 0 0 0 0
  have g : s.yyx * s.yxy * s.yxy + 0 = 1 * s.yyx * 1 + 0 :=
    P 1 1 2 1 2 0 2 2 2 0 0 0 0 0 0
  have t : s.yxy * s.yxx₁ * s.xyx₀ + 0 = s.xyx₁ * s.yxx₁ * 1 + 0 :=
    P 1 2 1 2 1 2 2 2 0 0 0 0 0 0 0
  have u : s.yxx₀ * s.yyx * s.M 1 0 + 0 = s.M 0 0 * 1 * 1 + 0 :=
    P 1 2 2 2 2 2 0 0 2 0 0 0 0 0 0
  have v : s.xxy₀ * s.M 0 0 * s.xyx₀ + 0 = s.yyx * s.M 1 0 * 1 + 0 :=
    P 2 2 1 2 2 1 0 2 0 0 0 0 0 0 0
  simp only [h.yyx,h.xyx₀,h.xxy₀,add_zero,mul_one,one_mul] at p q r a g t u v
  have c : s.yxx₀ = 1 := mul_right_cancel₀ nz (by rw [v,u,one_mul,v])
  rw [c,one_mul] at p
  refine ⟨h,a,r,?_,c,p,?_,?_⟩
  · rwa [r,mul_one] at q
  · rwa [p,mul_one,mul_one,eq_comm] at t
  · rwa [pow_two]

end CatLib.EvenE6.Coordinates
