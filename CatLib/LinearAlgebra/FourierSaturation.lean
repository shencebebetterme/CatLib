/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:32:15 +08:00
-/
module

public import CatLib.LinearAlgebra.FourierKernel
public import CatLib.LinearAlgebra.SpectralDistribution

/-! # Saturation of a Fourier kernel

When the endpoint bound is attained on two strictly positive
densities, every matrix entry attains its upper bound in real part.
Testing the two marginal identities against the constant function
then forces the product of the trace supports to equal one.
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

theorem form_re (f : I → ℝ) (g : J → ℝ) :
    (T.form F G (fun i => f i) (fun j => g j)).re =
      ∑ i, ∑ j, f i * g j * (T.kernel F G i j).re := by
  simp only [form,Complex.re_sum,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem form_factor (h : ∀ i j, (T.kernel F G i j).re = F.mass t i * G.mass u j)
    (f : I → ℝ) (g : J → ℝ) :
    (T.form F G (fun i => f i) (fun j => g j)).re =
      (∑ i, F.mass t i * f i) * ∑ j, G.mass u j * g j := by
  rw [T.form_re,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [h]; ring

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] {T}

theorem kernel_saturated (h : T.Bound 1)
    (d : Distribution (F.mass t)) (e : Distribution (G.mass u))
    (eq : T.form F G (d.power 1) (e.power 1) = 1) (i : I) (j : J) :
    (T.kernel F G i j).re = F.mass t i * G.mass u j := by
  have r : (T.form F G (fun i => d.value i) (fun j => e.value j)).re = 1 := by
    rw [← funext d.power_one,← funext e.power_one,eq,Complex.one_re]
  rw [T.form_re] at r
  have u' : (∑ i, ∑ j, d.value i * e.value j * (F.mass t i * G.mass u j)) = 1 := by
    rw [← mul_one (1:ℝ)]
    conv_rhs => lhs; rw [← d.total]
    conv_rhs => rhs; rw [← e.total]
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have b (a : I) (b : J) :=
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (kernel_le F G h a b))
      (mul_pos (d.pos a) (e.pos b)).le
  have k := (sum_eq_sum_iff_of_le (fun a _ => sum_le_sum fun c _ => b a c)).mp
    (r.trans u'.symm) i (mem_univ _)
  exact mul_left_cancel₀ (mul_pos (d.pos i) (e.pos j)).ne'
    ((sum_eq_sum_iff_of_le (fun c _ => b i c)).mp k j (mem_univ _))

variable {x : A}
local notation "D" => T.source.expansion x
local notation "E" => T.target.expansion (T.transform x)

theorem support_of_kernel (n : x ≠ 0) (h : ∀ i j,
    (T.kernel (D).frame (E).frame i j).re = (D).frame.mass t i * (E).frame.mass u j) :
    T.source.size x * T.target.size (T.transform x) = 1 := by
  have l : T.source.schatten 1 x = T.source.size x * T.target.schatten 1 (T.transform x) := by
    have k := T.form_factor (D).frame (E).frame h (fun _ => 1) (E).value
    change (T.form _ _ 1 (E).coeff).re = _ at k
    rw [T.form_source (D) (E)] at k
    simpa only [Complex.re_sum,Pi.one_apply,mul_one,← Complex.ofReal_mul,Complex.ofReal_re,
      IsPositiveTrace.schatten_one,IsPositiveTrace.size_eq] using k
  have r : T.target.schatten 1 (T.transform x) =
      T.source.schatten 1 x * T.target.size (T.transform x) := by
    have k := T.form_factor (D).frame (E).frame h (D).value (fun _ => 1)
    change (T.form _ _ (D).coeff 1).re = _ at k
    rw [T.form_target (D) (E)] at k
    simpa only [Complex.re_sum,Pi.one_apply,mul_one,← Complex.ofReal_mul,Complex.ofReal_re,
      IsPositiveTrace.schatten_one,IsPositiveTrace.size_eq] using k
  rw [r,mul_left_comm,← mul_assoc] at l
  apply mul_left_cancel₀ (T.source.schatten_pos 1 n).ne'
  rw [mul_one,← mul_assoc]
  exact l.symm

end CatLib.TraceFourier
