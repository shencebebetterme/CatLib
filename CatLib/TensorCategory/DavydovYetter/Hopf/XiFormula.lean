/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:50:34 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Factorization

/-! # The R-matrix formula for the factorization map in FGS §5.5

The formula holds for every finite decomposition of the R-matrix
and every representative of the coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
open QuasitriangularStructure
attribute [local instance] hopfCop reverseHopf
local notation "T" => H ⊗[k] H
local notation "S" => antipode k («A» := H)
variable (q : QuasitriangularStructure k H)
local notation "P" => negative k H q
local notation "Q" => positive k H q
local notation "L" => leg k H
local notation "ι₀" => ofReverseBialgebra k H
local notation "Ξ" => xi k H q

variable {ι κ : Type*}

theorem leg_pair_sum (φ : A) (s : Finset ι) (t : Finset κ)
    (u : ι → T) (v : κ → T) :
    TensorProduct.map (L (∑ i ∈ s, u i)) (L (∑ j ∈ t, v j)) (comul (R := k) φ) =
      ∑ i ∈ s, ∑ j ∈ t, TensorProduct.map (L (u i)) (L (v j)) (comul (R := k) φ) := by
  classical
  have h : L (0 : T) = 0 := by ext; simp [leg_apply]
  induction s using Finset.induction_on with
  | empty => simp [h]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, leg_add, TensorProduct.map_add_left,
      LinearMap.add_apply, ih]
    congr 1
    clear ih
    induction t using Finset.induction_on with
    | empty => simp [h]
    | @insert b t hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, leg_add, TensorProduct.map_add_right,
        LinearMap.add_apply, ih]

theorem xi_dual_sum (φ : A) (s : Finset ι) (a b : ι → H)
    (e : q.R.val = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    Ξ (ofReverse k H φ) = ∑ i ∈ s, ∑ j ∈ s,
      (show D from φ).ofConv (S (a i) * b j) • (b i ⊗ₜ[k] a j) := by
  rw [xi_ofReverse, ← q.antipode_first_R, q.flipped_val, e]
  simp only [map_sum, LinearMap.rTensor_tmul, Algebra.TensorProduct.comm_tmul]
  rw [leg_pair_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    leg_pair k H _ _ _ _ φ

/-- The formula immediately preceding FGS Proposition 5.6. -/
theorem xi_formula (φ : A) (h : H) (s : Finset ι) (a b : ι → H)
    (e : q.R.val = ∑ i ∈ s, a i ⊗ₜ[k] b i) (r : Coalgebra.Repr k h κ) :
    Ξ (doubleSpace k H (φ ⊗ₜ[k] h)) = ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ r.index,
      (show D from φ).ofConv (S (a i) * b j) •
        ((b i * r.left m) ⊗ₜ[k] (a j * r.right m)) := by
  rw [doubleSpace_tmul, map_mul, xi_dual_sum k H q φ s a b e, xi_ofAlgebra, ← r.eq]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]

theorem xi_counit (x : B) :
    counit (R := k) (Ξ x) = counit (R := k) x := by
  let r := ℛ k x
  have t := congrArg (counit (R := k)) (Coalgebra.sum_counit_smul r)
  rw [xi, paired_apply, ← r.eq]
  have ec (p : (B) →ₐc[k] H) (t : B) : counit (R := k) (p.toCoalgHom.toLinearMap t) =
      counit (R := k) t := CoalgHomClass.counit_comp_apply p t
  simpa only [map_sum, TensorProduct.map_tmul, TensorProduct.counit_tmul, map_smul, smul_eq_mul,
    ec, mul_comm] using t

end CatLib.DavydovYetter.Hopf
