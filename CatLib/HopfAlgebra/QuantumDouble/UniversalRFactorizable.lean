/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:27:27 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalR

/-! # Factorizability of the Drinfeld double

The two tensor factors of R₂₁R give bases of the double, with the same
pair of indices. The usual ordered basis uses H first. Applying the
inverse antipode exchanges the two factors and proves that the reversed
products likewise form a basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "B" => reconstructed k H
local notation "D" => WithConv (Dual k H)

/-- The second normal form of the double, with the dual factor first. -/
def reverseOrderedEquiv : D ⊗[k] H ≃ₗ[k] B :=
  (TensorProduct.comm k D H) ≪≫ₗ
    TensorProduct.congr (LinearEquiv.ofBijective (antipode k) (finite_antipode_bijective k H))
      (dualCopAntipode k H) ≪≫ₗ
    orderedEquiv k H ≪≫ₗ (finite_antipode_bijective k (B)).inverse

@[simp] theorem reverseOrderedEquiv_tmul (φ : D) (a : H) :
    reverseOrderedEquiv k H (φ ⊗ₜ[k] a) = ofDual k H φ * ofAlgebra k H a := by
  apply (finite_antipode_bijective k (B)).1
  change antipode k ((finite_antipode_bijective k (B)).inverse
    (ofAlgebra k H (antipode k a) * ofDual k H (dualCopAntipode k H φ))) = _
  rw [HasBijectiveAntipode.antipode_inverse, antipode_mul_antidistrib, antipode_ofAlgebra,
    antipode_ofDual]

/-- The Drinfeld–Reshetikhin map for the double, contracting R₂₁R on its second leg. -/
def drinfeldMap (φ : Dual k (B)) : B :=
  TensorProduct.rid k (B) (φ.lTensor (B)
    (Algebra.TensorProduct.comm k (B) (B) (universalR k H).val * (universalR k H).val))

/-- The explicit coordinate formula for the map, in any basis. -/
theorem drinfeldMap_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι k H) (φ : Dual k (B)) :
    drinfeldMap k H φ = ∑ p : ι × ι,
      φ (ofAlgebra k H (b p.1) * ofDual k H (toConv (b.coord p.2))) •
        (ofDual k H (toConv (b.coord p.1)) * ofAlgebra k H (b p.2)) := by
  let M : B ⊗[k] B →ₗ[k] B := (TensorProduct.rid k (B)).toLinearMap ∘ₗ φ.lTensor (B)
  change M _ = _
  rw [universalR_eq_sum k H b, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, map_sum, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  rfl

/-- The two ordered bases identify the dual of the double with the double itself. -/
def drinfeldEquiv : Dual k (B) ≃ₗ[k] B :=
  let b := Module.finBasis k H
  let d := coordinateBasis k H b
  let p := (b.tensorProduct d).map (orderedEquiv k H)
  let q := (d.tensorProduct b).map (reverseOrderedEquiv k H)
  p.dualBasis.equiv q (Equiv.refl _)

private theorem basis_contraction {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (p q : Basis ι K V) (φ : Dual K V) :
    p.dualBasis.equiv q (Equiv.refl _) φ = ∑ n, φ (p n) • q n := by
  classical
  let L := p.dualBasis.equiv q (Equiv.refl _)
  have eq := congrArg L (p.dualBasis.sum_repr φ)
  simpa only [L, map_sum, map_smul, Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_repr]
    using eq.symm

/-- The basis identification is exactly contraction by the monodromy tensor. -/
theorem drinfeldEquiv_apply (φ : Dual k (B)) : drinfeldEquiv k H φ = drinfeldMap k H φ := by
  let b := Module.finBasis k H
  rw [drinfeldEquiv, basis_contraction, drinfeldMap_eq_sum k H b]
  apply Finset.sum_congr rfl
  rintro ⟨a,c⟩ _
  simp only [Basis.map_apply, Basis.tensorProduct_apply, orderedEquiv_tmul,
    reverseOrderedEquiv_tmul, coordinateBasis_apply, b]

/-- Factorizability in arbitrary characteristic. -/
theorem drinfeldMap_bijective : Function.Bijective (drinfeldMap k H) := by
  rw [show drinfeldMap k H = (drinfeldEquiv k H : Dual k (B) → B) by
    funext φ
    exact (drinfeldEquiv_apply k H φ).symm]
  exact (drinfeldEquiv k H).bijective

/-- The canonical double fails triangularity as soon as dim H exceeds one. -/
theorem not_isTriangular (dim : 1 < finrank k H) : ¬ (quasitriangular k H).IsTriangular := by
  intro ht
  have ht' := congrArg (fun w : (B ⊗[k] B)ˣ => w.val) ht
  change ((universalR k H)⁻¹).val =
    Algebra.TensorProduct.comm k (B) (B) (universalR k H).val at ht'
  have all (φ : Dual k (B)) : drinfeldMap k H φ = φ 1 • (1 : B) := by
    rw [drinfeldMap, ← ht', Units.inv_mul, Algebra.TensorProduct.one_def,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have surj : Function.Surjective (Algebra.linearMap k (B)) := by
    intro a
    obtain ⟨φ, rfl⟩ := (drinfeldMap_bijective k H).2 a
    exact ⟨φ 1, (Algebra.algebraMap_eq_smul_one _).trans (all φ).symm⟩
  have bound := LinearMap.finrank_le_finrank_of_surjective surj
  rw [finrank_reconstructed, Module.finrank_self] at bound
  nlinarith

end CatLib.QuantumDouble
