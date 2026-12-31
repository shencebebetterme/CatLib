/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:55:29 +08:00
-/
module
public import CatLib.TensorCategory.SquaredNorm
public import CatLib.FusionCategory.Dimension.IntrinsicBasic

/-! # Divisibility and the labeled squared norms

The same finite family of scalars can be evaluated over more than one
field. Equality after embedding keeps track of each denominator and
also of the sum that occurs in the numerator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000


/-- The intrinsic square in Theorem 1.1, indexed by simple classes. -/
def NormDivisibility (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C] : Prop :=
  ∀ i : SimpleClass C, IsIntegral ℤ (TensorCategory.globalDim k C ^ 2 / squaredNorm k i.rep)

variable {k L : Type*} [Field k] [Field L]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory L D]

theorem NormDivisibility.simple [IsAlgClosed k] (h : NormDivisibility k C) (X : C) [Simple X] :
    IsIntegral ℤ (TensorCategory.globalDim k C ^ 2 / squaredNorm k X) := by
  rw [← FusionCategory.squaredNorm_congr k (SimpleClass.repOfIso X)]
  exact h _

theorem NormDivisibility.root [IsAlgClosed k] (h : NormDivisibility k C) (X : C) [Simple X]
    {z : k} (hz : z ^ 2 = squaredNorm k X) :
    IsIntegral ℤ (TensorCategory.globalDim k C / z) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [div_pow, hz]
  exact h.simple X

/-- A change of field preserves and reflects integrality of a quotient. -/
theorem quotient_iff (f : k →+* L) (x y : k) :
    IsIntegral ℤ (f x ^ 2 / f y) ↔ IsIntegral ℤ (x ^ 2 / y) := by
  rw [← map_pow, ← map_div₀]
  exact isIntegral_algHom_iff f.toIntAlgHom f.injective

/-- A presentation of all squared norms over a common field of definition. -/
theorem presentation_iff {I : Type*} [Fintype I] (w : I → k)
    (f : k →+* L) (e : I ≃ SimpleClass D)
    (he : ∀ i, squaredNorm L (e i).rep = f (w i)) :
    NormDivisibility L D ↔ ∀ i, IsIntegral ℤ ((∑ j, w j) ^ 2 / w i) := by
  let := SimpleClass.fintype L D
  have dim : TensorCategory.globalDim L D = f (∑ j, w j) := by
    rw [FusionCategory.globalDim_eq_sum_squaredNorm, map_sum]
    exact (Fintype.sum_equiv e _ _ fun i => (he i).symm).symm
  unfold NormDivisibility
  rw [← e.forall_congr_right, dim]
  exact forall_congr' fun i => by rw [he, quotient_iff]

/-- The two categories may live in unrelated universes. -/
theorem transport_iff (f : k →+* L) (e : SimpleClass C ≃ SimpleClass D)
    (he : ∀ i, squaredNorm L (e i).rep = f (squaredNorm k i.rep)) :
    NormDivisibility L D ↔ NormDivisibility k C := by
  let := SimpleClass.fintype k C
  rw [presentation_iff (fun i : SimpleClass C => squaredNorm k i.rep) f e he]
  unfold NormDivisibility
  rw [FusionCategory.globalDim_eq_sum_squaredNorm]

end CatLib.Frobenius.Fields
