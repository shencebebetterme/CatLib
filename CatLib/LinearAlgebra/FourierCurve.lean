/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:32:57 +08:00
-/
module

public import CatLib.LinearAlgebra.FourierSaturation
public import CatLib.LinearAlgebra.StripMaximum

/-! # The Fourier interpolation function and its equality cases

The same scalar function detects equality at an interior point
of the strip and equality in the derivative bound at zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.TraceFourier
open Finset WeightedLp
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 600000
variable {I J A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (T : TraceFourier t u)
    [Fintype I] [Fintype J] (F : PartialFrame I A) (G : PartialFrame J B)
    (d : Distribution (F.mass t)) (e : Distribution (G.mass u))

def curve (z : ℂ) := T.form F G (d.power z) (e.power z)

theorem curve_regular : StripRegular (T.curve F G d e) := by
  apply StripCurve.scalar
  apply StripCurve.sum
  intro i
  apply StripCurve.sum
  intro j
  exact .smul ((d.power_regular i).mul (e.power_regular j)) (.const _)

theorem curve_deriv : HasDerivAt (T.curve F G d e)
    (T.form F G d.tangent (e.power 0) + T.form F G (d.power 0) e.tangent) 0 := by
  unfold curve form
  simp only [← sum_add_distrib,← add_mul]
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
  exact ((d.power_deriv i).fun_mul (e.power_deriv j)).mul_const _

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] {T}

theorem curve_bound (h : T.Bound 1) (z : ℂ) (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ‖T.curve F G d e z‖ ≤ 1 :=
  form_le F G h (by constructor <;> linarith [hz.1,hz.2]) _ _
    (d.power_bound (F.mass_pos T.source) hz) (e.power_bound (G.mass_pos T.target) hz)

variable {x : A}
local notation "D" => T.source.expansion x
local notation "E" => T.target.expansion (T.transform x)

theorem support_of_curve (h : T.Bound 1) (n : x ≠ 0)
    {v : Distribution ((D).frame.mass t)} {w : Distribution ((E).frame.mass u)}
    (eq : T.curve (D).frame (E).frame v w 1 = 1) :
    T.source.size x * T.target.size (T.transform x) = 1 :=
  support_of_kernel n (kernel_saturated _ _ h v w eq)

theorem support_of_interior (h : T.Bound 1) (n : x ≠ 0)
    {v : Distribution ((D).frame.mass t)} {w : Distribution ((E).frame.mass u)}
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (eq : T.curve (D).frame (E).frame v w r = 1) :
    T.source.size x * T.target.size (T.transform x) = 1 :=
  support_of_curve h n (((T.curve_regular _ _ v w).end_of_interior (curve_bound _ _ v w h)
    hr (eq ▸ norm_one)).trans eq)

theorem support_of_flat (h : T.Bound 1) (n : x ≠ 0)
    {v : Distribution ((D).frame.mass t)} {w : Distribution ((E).frame.mass u)}
    (eq : T.curve (D).frame (E).frame v w 0 = 1)
    (hd : HasDerivAt (T.curve (D).frame (E).frame v w) 0 0) :
    T.source.size x * T.target.size (T.transform x) = 1 :=
  support_of_curve h n (((T.curve_regular _ _ v w).end_of_flat (curve_bound _ _ v w h)
    (eq ▸ norm_one) hd).trans eq)

end CatLib.TraceFourier
