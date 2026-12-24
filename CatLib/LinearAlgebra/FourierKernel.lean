/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:30:41 +08:00
-/
module

public import CatLib.LinearAlgebra.HausdorffYoung

/-! # Fourier kernels in orthogonal partial-isometry frames

The two singular frames determine a complex matrix, with absolute
values bounded by the products of trace masses. Pairing against the
original singular values collapses either index by Plancherel.
-/

@[expose] public section
noncomputable section
namespace CatLib.TraceFourier
open Finset WeightedLp
open scoped Classical ComplexOrder
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 550000
variable {I J A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (T : TraceFourier t u)
    (F : PartialFrame I A) (G : PartialFrame J B)

def kernel (i : I) (j : J) := u (star (G.vec j) * T.transform (F.vec i))

variable [Fintype I] [Fintype J]

def form (f : I → ℂ) (g : J → ℂ) : ℂ :=
  ∑ i, ∑ j, f i * g j * T.kernel F G i j

theorem form_eq (f : I → ℂ) (g : J → ℂ) :
    T.form F G f g = u (star (G.combine (star g)) * T.transform (F.combine f)) := by
  simp only [form,kernel,PartialFrame.combine_eq,star_sum,star_smul,Pi.star_apply,
    star_star,map_sum,map_smul,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem form_smul (c d : ℂ) (f : I → ℂ) (g : J → ℂ) :
    T.form F G (c • f) (d • g) = c * d * T.form F G f g := by
  simp only [form,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {x : A} (D : SingularExpansion x) (E : SingularExpansion (T.transform x))

theorem form_source (f : D.Index → ℂ) :
    T.form D.frame E.frame f E.coeff = ∑ i, (D.frame.mass t i : ℂ) * D.value i * f i := by
  have e : star E.coeff = E.coeff := by ext1 i; simp [SingularExpansion.coeff]
  rw [T.form_eq,e,E.combine,T.plancherel]
  conv_lhs => arg 2; lhs; arg 1; rw [← D.combine]
  rw [D.frame.pairing T.source]
  simp [SingularExpansion.coeff]

theorem form_target (g : E.Index → ℂ) :
    T.form D.frame E.frame D.coeff g = ∑ j, (E.frame.mass u j : ℂ) * E.value j * g j := by
  rw [T.form_eq,D.combine]
  conv_lhs => arg 2; rhs; rw [← E.combine]
  rw [E.frame.pairing T.target]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply,star_star,SingularExpansion.coeff]
  ring

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] {T}

omit [Fintype I] [Fintype J] in
theorem kernel_le (h : T.Bound 1) (i : I) (j : J) :
    ‖T.kernel F G i j‖ ≤ F.mass t i * G.mass u j := by
  have k := T.target.holder (a := 1) (by simp) (G.vec j) (T.transform (F.vec i))
  rw [sub_self] at k
  refine k.trans ((mul_le_mul_of_nonneg_left (h _) (T.target.schatten_nonneg _ _)).trans_eq ?_)
  rw [T.source.schatten_partial (F.partial_iso i) (F.nonzero i) (by simp),
    T.target.schatten_partial (G.partial_iso j) (G.nonzero j) (by simp),Real.rpow_one,
    Real.rpow_one,one_mul,mul_comm]
  rfl

theorem form_le (h : T.Bound 1) {a : ℝ} (ha : a ∈ Set.Icc (1/2 : ℝ) 1)
    (f : I → ℂ) (g : J → ℂ) (hf : lp (F.mass t) a f ≤ 1) (hg : lp (G.mass u) a g ≤ 1) :
    ‖T.form F G f g‖ ≤ 1 := by
  have r : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1],ha.2⟩
  have v := hausdorff_young h ha (F.combine f)
  rw [T.source.schatten_combine r] at v
  have e : T.target.schatten a (G.combine (star g)) ≤ 1 := by
    rw [← T.target.schatten_star r,G.star_combine,star_star,T.target.schatten_combine r,
      G.mass_adjoint T.target]
    exact hg
  rw [T.form_eq]
  exact (T.target.holder r _ _).trans ((mul_le_of_le_one_right
    (T.target.schatten_nonneg _ _) (v.trans hf)).trans e)

end CatLib.TraceFourier
