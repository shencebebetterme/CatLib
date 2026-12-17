/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:20:18 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.RingFiberPair
public import CatLib.HopfAlgebra.ComoduleCoefficients

/-! # Matrix coefficients of tensor words (EGNO 5.11.9)

Use the recovery isomorphism of 5.4.1 to multiply coefficients.
The tensor basis gives the reverse inclusion without any condition
on the dimension of the bialgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory Limits MonoidalCategory MatrixCoefficient finiteRational Module
open scoped Pointwise ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
local notation "C" => FiniteRightComodule k H
local notation "F" => forget k H
local notation "cs" => coefficientSpace (WithConv.linearEquiv k (H →ₗ[k] k))

section Coefficients

variable [HasCoend (bifunctor (forget k H))]

theorem coefficient_mem (X : C) (φ : Dual k X.obj) (x : X.obj) :
    recoverCoeff k H (coeff F X φ x) ∈ cs X :=
  Submodule.subset_span ⟨x, φ, fun a => (recoverCoeff_coeff k H a X φ x).symm⟩

theorem coefficientSpace_le (X : C) {P : Submodule k H}
    (h : ∀ (φ : Dual k X.obj) (x : X.obj), recoverCoeff k H (coeff F X φ x) ∈ P) :
    cs X ≤ P := by
  apply Submodule.span_le.mpr
  rintro c ⟨x, φ, hc⟩
  have he : c = recoverCoeff k H (coeff F X φ x) := by
    apply functional_ext k H
    exact fun a => (hc a).symm.trans (recoverCoeff_coeff k H a X φ x).symm
  exact he.symm ▸ h φ x

theorem coefficientSpace_le_of_basis (X : C) {P : Submodule k H}
    {ι : Type*} [Fintype ι] (b : Basis ι k X.obj)
    (h : ∀ i j, recoverCoeff k H (coeff F X (b.coord i) (b j)) ∈ P) : cs X ≤ P := by
  apply coefficientSpace_le X
  intro φ x
  change recoverCoeff k H ((bilinear F X).flip x φ) ∈ P
  rw [← b.sum_dual_apply_smul_coord φ, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.flip_apply]
  apply Submodule.smul_mem
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, map_smul]
  exact P.smul_mem _ (h i j)

end Coefficients

/-- Exactly the products of the two spaces, in the order of the factors. -/
theorem coefficientSpace_tensor (X Y : C) : cs (X ⊗ Y) = cs X * cs Y := by
  let : HasCoend (bifunctor F) := (RingFiberPair.comodules (BialgCat.of k H)).coendExists
  apply le_antisymm
  · let b := finBasis k X.obj
    let c := finBasis k Y.obj
    apply coefficientSpace_le_of_basis (X ⊗ Y) (tensorBasis F X Y b c)
    rintro ⟨i, j⟩ ⟨m, n⟩
    erw [tensorBasis_coord F X Y b c i j, tensorBasis_apply F X Y b c m n,
      ← coeff_mul_coeff F X Y (b.coord i) (c.coord j) (b m) (c n), recoverCoeff_mul]
    exact Submodule.mul_mem_mul (coefficient_mem _ _ _) (coefficient_mem _ _ _)
  · unfold coefficientSpace
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ⟨x, φ, ha⟩, b, ⟨y, ψ, hb⟩, rfl⟩
    have h₁ : a = recoverCoeff k H (coeff F X φ x) :=
      functional_ext k H _ _ fun f => (ha f).symm.trans (recoverCoeff_coeff k H f X φ x).symm
    have h₂ : b = recoverCoeff k H (coeff F Y ψ y) :=
      functional_ext k H _ _ fun f => (hb f).symm.trans (recoverCoeff_coeff k H f Y ψ y).symm
    change a * b ∈ cs (X ⊗ Y)
    rw [h₁, h₂, ← recoverCoeff_mul, coeff_mul_coeff]
    exact coefficient_mem _ _ _

/-- The empty tensor word contributes exactly the scalar multiples of 1. -/
theorem coefficientSpace_unit (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    coefficientSpace (WithConv.linearEquiv k (H →ₗ[k] k)) (𝟙_ (FiniteRightComodule k H)) = 1 := by
  let X := unit k H
  let e := unitEquiv k H
  have act (a : WithConv (H →ₗ[k] k)) (x : X.obj) : a • x = a.ofConv 1 • x := by
    obtain ⟨r, rfl⟩ := e.symm.surjective x
    change a • (unitEquiv k H).symm r = _
    refine (contract_coact (WithConv.linearEquiv k (H →ₗ[k] k)) (unit k H) a
      ((unitEquiv k H).symm r)).symm.trans ?_
    change contract X.obj a.ofConv ((unit k H).coaction.coact ((unitEquiv k H).symm r)) = _
    rw [unit_coact, contract_tmul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro c ⟨x, φ, hc⟩
    refine Submodule.mem_one.mpr ⟨φ x, ?_⟩
    apply functional_ext k H
    intro a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    exact (mul_comm _ _).trans ((map_smul φ (a.ofConv 1) x).symm.trans
      ((congrArg φ (act a x).symm).trans (hc a)))
  · apply Submodule.one_le.mpr
    refine Submodule.subset_span ⟨e.symm 1, e.toLinearMap, fun a => ?_⟩
    change e (a • e.symm 1) = a.ofConv 1
    rw [act, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end CatLib.FiniteRightComodule
