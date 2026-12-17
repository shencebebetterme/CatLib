/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:10:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightCyclic
public import CatLib.HopfAlgebra.Quantum.WeightMonoidal
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening

/-! # Rank-one calculations for representations of short weight range

In particular, tensor products of two minuscule modules have all simple
coroot coordinates between `-2` and `2`. The integral grading bounds
divided powers even at orders with vanishing quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k ι : Type u} [Field k] {D : Datum k ι} (X : WeightModule D)
  (h : ∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2)
  {a : ι → ℤ} {x : X.obj.V} (hx : X.p.proj a x = x)

include hx in
theorem hasWeight_of_proj : HasWeight D X.obj a x := by
  intro i
  have e := LinearMap.congr_fun (X.p.projectors.toral a i) x
  change X.obj.ρ _ (X.p.proj a x) = weight (D.param i) (a i) • X.p.proj a x at e
  rwa [hx] at e

include hx in
theorem proj_dp_of_proj (s : Half) (i : ι) (n : ℕ) :
    X.p.proj (a + displacement D s i n) (X.obj.ρ (dp D s i n) x) =
      X.obj.ρ (dp D s i n) x := by
  rw [proj_dp, add_sub_cancel_right, hx]

include h in
theorem dp_vanish_of_bound (s : Half) (i : ι) (m : ℕ) (hm : m > 2) :
    X.obj.ρ (dp D s i m) = 0 := by
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  apply X.p.vanishing
  apply lt_of_le_of_lt _ hm
  exact Finset.sup_le (fun b _ => by have := h b i; omega)

include h hx in
theorem dp_vanish_of_degree (s : Half) (i : ι) (n : ℕ)
    (hn : (a + displacement D s i n) i < -2 ∨ 2 < (a + displacement D s i n) i) :
    X.obj.ρ (dp D s i n) x = 0 := by
  rw [← X.proj_dp_of_proj hx s i n]
  apply X.p.basis.ext_elem
  intro b
  have ne : X.p.degree b ≠ a + displacement D s i n := by
    intro e
    have he := h b i
    rw [e] at he
    omega
  rw [WeightBasis.proj_repr, ite_eq_right ne, map_zero, Finsupp.zero_apply]

include hx in
/-- At coordinate one, a lowering step has a left inverse on the raising kernel. -/
theorem raise_lower (i : ι) (hi : a i = 1) (he : X.obj.ρ (dp D .pos i 1) x = 0) :
    X.obj.ρ (dp D .pos i 1) (X.obj.ρ (dp D .neg i 1) x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, dp_pos_one_mul_neg D i 0, map_add,
    LinearMap.add_apply, map_mul, Module.End.mul_apply, he, map_zero, zero_add, dp_zero,
    one_mul, (X.hasWeight_of_proj hx).factor D, hi]
  simp [quantumInteger_one]

include h hx in
/-- At coordinate zero, a highest vector is also lowest. The argument uses
`E F⁽²⁾`, so no specialized quantum integer other than a unit is cancelled. -/
theorem lower_zero_of_raise_zero (i : ι) (hi : a i = 0)
    (he : X.obj.ρ (dp D .pos i 1) x = 0) : X.obj.ρ (dp D .neg i 1) x = 0 := by
  have hz := X.dp_vanish_of_degree h hx .neg i 2 (by simp [displacement, hi, D.diag])
  have e := congrArg (X.obj.ρ (dp D .pos i 1)) hz
  rw [← Module.End.mul_apply, ← map_mul, dp_pos_one_mul_neg D i 1, map_add,
    LinearMap.add_apply, map_mul, Module.End.mul_apply, he, map_zero, zero_add, map_mul,
    Module.End.mul_apply, (X.hasWeight_of_proj hx).factor D, hi, map_smul] at e
  have hm : quantumInteger k (D.param i) (-1) = -1 := by
    rw [← quantumInteger_one D i]
    simp only [quantumInteger, neg_neg]
    ring
  simpa [hm] using e

section Tensor
variable {K J : Type} [Field K] [CharZero K] {E : Datum K J}

/-- The tensor product of homogeneous vectors has the sum weight. -/
theorem proj_tmul (U V : WeightModule E) {a b : J → ℤ} {x : U.obj.V} {y : V.obj.V}
    (hx : U.p.proj a x = x) (hy : V.p.proj b y = y) :
    (tensor U V).p.proj (a+b) (x ⊗ₜ[K] y) = x ⊗ₜ[K] y := by
  apply (U.p.tensor V.p).basis.ext_elem
  rintro ⟨i,j⟩
  erw [WeightBasis.proj_repr (U.p.tensor V.p)]
  split
  · rfl
  rename_i hn
  symm
  by_contra he
  apply hn
  change (U.p.basis.tensorProduct V.p.basis).repr (x ⊗ₜ[K] y) (i,j) ≠ 0 at he
  rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at he
  have hu := U.p.proj_repr a x i
  have hv := V.p.proj_repr b y j
  rw [hx] at hu
  rw [hy] at hv
  change U.p.degree i + V.p.degree j = a + b
  split at hu <;> split at hv
  · rw [‹U.p.degree i = a›, ‹V.p.degree j = b›]
  · exact (left_ne_zero_of_mul he hv).elim
  · exact (right_ne_zero_of_mul he hu).elim
  · exact (right_ne_zero_of_mul he hu).elim

end Tensor

end CatLib.QuantumGroup.Lusztig.WeightModule
