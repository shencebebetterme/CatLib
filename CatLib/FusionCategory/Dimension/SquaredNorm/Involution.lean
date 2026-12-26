/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The double mate on the multiplicity spaces of a balanced object is an involution.
-/
public import CatLib.FusionCategory.Dimension.SquaredNorm.Balanced
public import CatLib.FusionCategory.Dimension.SquaredNorm.Decomp
public import CatLib.FusionCategory.Dimension.SquaredNorm.InvolutionTrace
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section
open CatLib
/-! # The double mate as an involution -/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} [Fintype I]
variable {X : I → C} (Y : I → C) [∀ i, ExactPairing (X i) (Y i)] [∀ i, ExactPairing (Y i) (X i)]
variable {V : C} (V' : C) [ExactPairing V V'] [ExactPairing V' V]

/-- The matrix of the double mate of the projections of a decomposition, paired with the
inclusions: the scalar of `ι i a ≫ twist (π i b)`. -/
noncomputable def theta (D : Decomp X V) (i : I) (a b : Fin (D.m i)) : k :=
  endScalar k (D.ι i a ≫ twist V V' (X i) (Y i) (D.π i b))

/-- The matrix of the double mate of the inclusions of a decomposition, paired with the
projections: the scalar of `twist (ι i a) ≫ π i b`. -/
noncomputable def theta' (D : Decomp X V) (i : I) (a b : Fin (D.m i)) : k :=
  endScalar k (twist (X i) (Y i) V V' (D.ι i a) ≫ D.π i b)

/-- The trace of the matrix `theta`. -/
noncomputable def tau (D : Decomp X V) (i : I) : k :=
  ∑ a, theta (k := k) Y V' D i a a

variable (D : Decomp X V) (hX : IsFrame k X)

include hX

/-- The right trace of `π i b ≫ ι i a`. -/
theorem rightTrace_π_ι (i : I) (a b : Fin (D.m i)) :
    Pivotal.rightTrace V V' (D.π i b ≫ D.ι i a) =
      theta (k := k) Y V' D i a b • Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) := by
  rw [rightTrace_comp (X i) (Y i) V V' (D.ι i a) (D.π i b),
    (hX.split i).eq_smul (D.ι i a ≫ twist V V' (X i) (Y i) (D.π i b)),
    Pivotal.rightTrace_smul]
  rfl

/-- The left trace of `π i b ≫ ι i a`. -/
theorem leftTrace_π_ι (i : I) (a b : Fin (D.m i)) :
    Pivotal.leftTrace V V' (D.π i b ≫ D.ι i a) =
      theta' (k := k) Y V' D i a b • Pivotal.leftTrace (X i) (Y i) (𝟙 (X i)) := by
  rw [leftTrace_comp (X i) (Y i) V V' (D.ι i a) (D.π i b),
    (hX.split i).eq_smul (twist (X i) (Y i) V V' (D.ι i a) ≫ D.π i b),
    Pivotal.leftTrace_smul]
  rfl

omit [MonoidalLinear k C] in
/-- The matrices `theta'` and `theta` are inverse to each other. -/
theorem theta'_mul_theta [DecidableEq I] (i : I) (a c : Fin (D.m i)) :
    ∑ b, theta' (k := k) Y V' D i a b * theta (k := k) Y V' D i b c =
      if a = c then 1 else 0 := by
  have h := D.comp_eq_sum hX (twist (X i) (Y i) V V' (D.ι i a))
    (twist V V' (X i) (Y i) (D.π i c))
  rw [← twist_comp, D.ι_π] at h
  simp only [theta, theta']
  rw [← h]
  split_ifs with hac
  · rw [twist_id, (hX.split i).coeff_id]
  · rw [twist_zero, endScalar_zero]

/-- The right trace of the identity of `V` in terms of the traces of the members of the
frame. -/
theorem rightTrace_id_eq_sum :
    Pivotal.rightTrace V V' (𝟙 V) =
      ∑ i, tau (k := k) Y V' D i • Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) := by
  conv_lhs => rw [← D.total]
  rw [Pivotal.rightTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pivotal.rightTrace_sum, tau, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => rightTrace_π_ι Y V' D hX i a a

section balanced

variable (hbal : ∀ f : V ⟶ V, Pivotal.rightTrace V V' f = Pivotal.leftTrace V V' f)
  (hn : ∀ i, IsNormalized (X i) (Y i))
  (hd : ∀ i, Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)

include D hbal hn hd

/-- When the two traces agree on `V`, the matrices `theta` and `theta'` coincide. -/
theorem theta_eq_theta' (i : I) (a b : Fin (D.m i)) :
    theta (k := k) Y V' D i a b = theta' (k := k) Y V' D i a b := by
  have h := hbal (D.π i b ≫ D.ι i a)
  rw [rightTrace_π_ι Y V' D hX, leftTrace_π_ι Y V' D hX, ← hn i] at h
  by_contra hne
  apply hd i
  have h0 : (theta (k := k) Y V' D i a b - theta' (k := k) Y V' D i a b) •
      Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) = 0 := by
    rw [sub_smul, h, sub_self]
  rw [← one_smul k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i))),
    ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_smul, h0, smul_zero]

/-- When the two traces agree on `V`, the matrix `theta` squares to the identity. -/
theorem theta_mul_theta [DecidableEq I] (i : I) (a c : Fin (D.m i)) :
    ∑ b, theta (k := k) Y V' D i a b * theta (k := k) Y V' D i b c =
      if a = c then 1 else 0 := by
  rw [← theta'_mul_theta Y V' D hX i a c]
  exact Finset.sum_congr rfl fun b _ => by
    rw [theta_eq_theta' Y V' D hX hbal hn hd i a b]

/-- When the two traces agree on `V` and the field has characteristic zero, the trace of the
matrix `theta` is an integer. -/
theorem exists_int_tau [DecidableEq I] [CharZero k] (i : I) :
    ∃ z : ℤ, tau (k := k) Y V' D i = z := by
  have h : Matrix.of (fun a b => theta (k := k) Y V' D i a b) *
      Matrix.of (fun a b => theta (k := k) Y V' D i a b) = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact theta_mul_theta Y V' D hX hbal hn hd i a c
  obtain ⟨z, hz⟩ := exists_int_trace_of_mul_self_eq_one _ h
  exact ⟨z, by rw [← hz]; rfl⟩

end balanced

end SquaredNorm
