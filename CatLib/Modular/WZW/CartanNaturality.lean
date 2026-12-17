/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:50:42 +08:00
-/
module

public import CatLib.Modular.WZW.CartanFactor
public import CatLib.HopfAlgebra.Quantum.WeightMonoidal
public import CatLib.HopfAlgebra.Quantum.WeightAbelian

/-! # The Cartan factor is natural for integral weight modules

Weight projections distinguish degrees with equal torus characters. The
Cartan operator is scalar on each pair of weight spaces, hence independent
of the choice of basis within each degree and natural in both variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)

/-- Specialized modules with a chosen integral grading. All intertwiners
must preserve it, even when different weights have the same torus action. -/
abbrev WeightModules := WeightModule (t.quantumDatum k)

/-- The underlying representation lies in the full subcategory admitting a grading. -/
def forgetWeights : t.WeightModules k ⥤ t.GradedRep k where
  obj X := ⟨X.obj, X.Index, ⟨X.p⟩⟩
  map f := ObjectProperty.homMk f.val

instance : (t.forgetWeights k).Faithful where
  map_injective h := WeightModule.hom_ext (congrArg (fun f => f.hom) h)

variable {X Y : t.WeightModules k}
local notation "L" => Fin t.rank → ℤ

/-- The Cartan operator is scalar on each pair of homogeneous subspaces,
including when the weight multiplicities are larger than one. -/
theorem cartanFactor_homogeneous {a b : L} {x : X.obj.V} {y : Y.obj.V}
    (hx : ∀ i, X.p.basis.repr x i ≠ 0 → X.p.degree i = a)
    (hy : ∀ j, Y.p.basis.repr y j ≠ 0 → Y.p.degree j = b) :
    t.cartanFactor k X.p Y.p (x ⊗ₜ[ℂ] y) = t.cartanPhase k a b • (x ⊗ₜ[ℂ] y) := by
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.V)
  let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.V)
  let B := X.p.basis.tensorProduct Y.p.basis
  rw [← B.sum_repr (x ⊗ₜ[ℂ] y), map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases h : B.repr (x ⊗ₜ[ℂ] y) (i,j) = 0
  · simp only [h, zero_smul, map_zero, smul_zero]
  have e := h
  rw [show B = X.p.basis.tensorProduct Y.p.basis from rfl,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at e
  dsimp only [B]
  rw [Basis.tensorProduct_apply, map_smul, cartanFactor_apply,
    hx i (right_ne_zero_of_mul e), hy j (left_ne_zero_of_mul e), smul_comm]

/-- Naturality in both variables for the maps of the integral weight category. -/
theorem cartanFactor_natural {X' Y' : t.WeightModules k} (f : X ⟶ X') (g : Y ⟶ Y') :
    (t.cartanFactor k X'.p Y'.p).toLinearMap ∘ₗ TensorProduct.map f.val.hom.hom g.val.hom.hom =
      TensorProduct.map f.val.hom.hom g.val.hom.hom ∘ₗ (t.cartanFactor k X.p Y.p).toLinearMap := by
  apply (X.p.basis.tensorProduct Y.p.basis).ext
  rintro ⟨i,j⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.tensorProduct_apply,
    TensorProduct.map_tmul, cartanFactor_apply, map_smul]
  exact t.cartanFactor_homogeneous k (X := X') (Y := Y')
    (WeightModule.preserves f i) (WeightModule.preserves g j)

private theorem basis_support (i j : X.Index) (h : X.p.basis.repr (X.p.basis i) j ≠ 0) :
    X.p.degree j = X.p.degree i := by
  by_cases e : j = i
  · rw [e]
  · simp [Ne.symm e] at h

/-- Moving a divided power in the first leg through the Cartan operator
translates its first weight by the full root displacement. -/
theorem cartanFactor_dp_left (s : Half) (l : Fin t.rank) (n : ℕ)
    (i : X.Index) (j : Y.Index) :
    t.cartanFactor k X.p Y.p
        (X.obj.ρ (dp (t.quantumDatum k) s l n) (X.p.basis i) ⊗ₜ[ℂ] Y.p.basis j) =
      t.cartanPhase k (X.p.degree i + displacement (t.quantumDatum k) s l n) (Y.p.degree j) •
        (X.obj.ρ (dp (t.quantumDatum k) s l n) (X.p.basis i) ⊗ₜ[ℂ] Y.p.basis j) :=
  t.cartanFactor_homogeneous k (X := X) (Y := Y)
    (X.p.shift s l n i) (t.basis_support k (X := Y) j)

/-- Moving a divided power in the second leg translates the second weight. -/
theorem cartanFactor_dp_right (s : Half) (l : Fin t.rank) (n : ℕ)
    (i : X.Index) (j : Y.Index) :
    t.cartanFactor k X.p Y.p
        (X.p.basis i ⊗ₜ[ℂ] Y.obj.ρ (dp (t.quantumDatum k) s l n) (Y.p.basis j)) =
      t.cartanPhase k (X.p.degree i) (Y.p.degree j + displacement (t.quantumDatum k) s l n) •
        (X.p.basis i ⊗ₜ[ℂ] Y.obj.ρ (dp (t.quantumDatum k) s l n) (Y.p.basis j)) :=
  t.cartanFactor_homogeneous k (X := X) (Y := Y)
    (t.basis_support k (X := X) i) (Y.p.shift s l n j)

end CatLib.WZW.DynkinType
