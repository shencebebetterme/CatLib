/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:35:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleAssociator
public import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! # The quasi-bialgebra of the DPR double

On four fluxes the pentagon is the inhomogeneous cocycle identity.
Applying the counit in the middle of Φ evaluates ω(a,1,c)⁻¹ = 1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open TensorProduct
open scoped BigOperators Classical
variable {G k : Type*} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => Algebra h n
local notation "E" => basis h n
local notation "P" => (fun g : G => E (g,1))
local notation "δ" => AlgHom.toLinearMap (coproduct h n)
local notation "d₃" => CompleteOrthogonalIdempotents.diagonal (k := k) (tripleProjections h n)
local notation "d₄" => CompleteOrthogonalIdempotents.diagonal (k := k) (CompleteOrthogonalIdempotents.tensor (k := k) (projections h n) (tripleProjections h n))

/-- Splitting the identity arrow at g forgets all cocycle factors. -/
theorem coproduct_projection (g : G) : coproduct h n (P g) =
    ∑ a : G, P a ⊗ₜ[k] P (a⁻¹*g) := by
  simp [coproduct_basis, conjugationCochain, n.left, n.right, n.middle]

private theorem sum_split {V : Type*} [AddCommMonoid V] (F : G → G → V) :
    ∑ g : G, ∑ a : G, F a (a⁻¹*g) = ∑ a : G, ∑ b : G, F a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Equiv.sum_comp (Equiv.mulLeft a⁻¹) (F a))

private theorem sum_split_weight {V : Type*} [AddCommMonoid V] (F : G → G → G → V) :
    ∑ g : G, ∑ a : G, F g a (a⁻¹*g) = ∑ a : G, ∑ b : G, F (a*b) a b := by
  simpa only [mul_inv_cancel_left] using sum_split (fun a b => F (a*b) a b)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
private theorem diagonal_first (f : G × G × G → k) :
    QuasiBialgebra.deltaFirst (k := k) (H := D) δ (d₃ f) = d₄ (fun s => f (s.1*s.2.1,s.2.2.1,s.2.2.2)) := by
  simp only [QuasiBialgebra.deltaFirst, CompleteOrthogonalIdempotents.diagonal_apply,
    Fintype.sum_prod_type, tripleArrow, map_sum, map_smul, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, coproduct_projection, TensorProduct.sum_tmul,
    TensorProduct.assoc_tmul, Finset.smul_sum]
  conv_lhs => enter [2, g]; rw [Finset.sum_comm]; enter [2,d]; rw [Finset.sum_comm]
  conv_lhs => enter [2,g]; rw [Finset.sum_comm]
  rw [← sum_split_weight (fun g a b => ∑ c : G, ∑ d : G,
    f (g,c,d) • (P a ⊗ₜ[k] (P b ⊗ₜ[k] (P c ⊗ₜ[k] P d))))]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

private theorem diagonal_middle (f : G × G × G → k) :
    QuasiBialgebra.deltaMiddle (k := k) (H := D) δ (d₃ f) = d₄ (fun s => f (s.1,s.2.1*s.2.2.1,s.2.2.2)) := by
  simp only [QuasiBialgebra.deltaMiddle, CompleteOrthogonalIdempotents.diagonal_apply,
    Fintype.sum_prod_type, tripleArrow, map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, coproduct_projection,
    TensorProduct.sum_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => enter [2,g]; rw [Finset.sum_comm]
  exact sum_split_weight (fun g b c => ∑ d : G, f (a,g,d) • (P a ⊗ₜ[k] (P b ⊗ₜ[k] (P c ⊗ₜ[k] P d))))

private theorem diagonal_last (f : G × G × G → k) :
    ((δ).lTensor D |>.lTensor D) (d₃ f) = d₄ (fun s => f (s.1,s.2.1,s.2.2.1*s.2.2.2)) := by
  simp only [CompleteOrthogonalIdempotents.diagonal_apply, Fintype.sum_prod_type, tripleArrow,
    map_sum, map_smul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, coproduct_projection,
    TensorProduct.tmul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact sum_split_weight (fun g c d => f (a,b,g) • (P a ⊗ₜ[k] (P b ⊗ₜ[k] (P c ⊗ₜ[k] P d))))

private theorem diagonal_prepend (f : G × G × G → k) :
    (1 : D) ⊗ₜ[k] d₃ f = d₄ (fun s => f s.2) := by
  rw [← sum_basis_one h n, TensorProduct.sum_tmul]
  simp only [CompleteOrthogonalIdempotents.diagonal_apply, Fintype.sum_prod_type, tripleArrow,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]

set_option maxHeartbeats 800000 in
private theorem diagonal_append (f : G × G × G → k) :
    QuasiBialgebra.appendOne (k := k) (H := D) (d₃ f) = d₄ (fun s => f (s.1,s.2.1,s.2.2.1)) := by
  unfold QuasiBialgebra.appendOne
  rw [← sum_basis_one h n]
  simp only [CompleteOrthogonalIdempotents.diagonal_apply, Fintype.sum_prod_type, tripleArrow,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul', map_sum,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  conv_rhs => enter [2,a,2,b]; rw [Finset.sum_comm]
  conv_rhs => enter [2,a]; rw [Finset.sum_comm]
  exact Finset.sum_comm

private theorem pentagon :
    ((δ).lTensor D |>.lTensor D) (associator h n).val * QuasiBialgebra.deltaFirst (k := k) (H := D) δ (associator h n).val =
    ((1 : D) ⊗ₜ[k] (associator h n).val) * QuasiBialgebra.deltaMiddle (k := k) (H := D) δ (associator h n).val *
      QuasiBialgebra.appendOne (k := k) (H := D) (associator h n).val := by
  let f (s : G × G × G) : k := ↑((ω s.1 s.2.1 s.2.2)⁻¹)
  let l (s : G × G × G × G) := f (s.1,s.2.1,s.2.2.1*s.2.2.2)
  let r (s : G × G × G × G) := f (s.1*s.2.1,s.2.2.1,s.2.2.2)
  let u (s : G × G × G × G) := f s.2
  let v (s : G × G × G × G) := f (s.1,s.2.1*s.2.2.1,s.2.2.2)
  let w (s : G × G × G × G) := f (s.1,s.2.1,s.2.2.1)
  have eq : l * r = u * v * w := by
    funext ⟨a,b,c,d⟩
    simpa only [Pi.mul_apply, l,r,u,v,w,f, mul_inv_rev, Units.val_mul, mul_assoc] using
      congrArg (fun t : kˣ => (↑(t⁻¹) : k)) (h a b c d)
  calc
    _ = d₄ l * d₄ r := congrArg₂ (· * ·) (diagonal_last h n f) (diagonal_first h n f)
    _ = d₄ (l*r) := (map_mul d₄ l r).symm
    _ = d₄ (u*v*w) := congrArg d₄ eq
    _ = d₄ u * d₄ v * d₄ w := (map_mul d₄ (u*v) w).trans
      (congrArg (· * d₄ w) (map_mul d₄ u v))
    _ = _ := (congrArg₂ (· * ·) (congrArg₂ (· * ·) (diagonal_prepend h n f)
      (diagonal_middle h n f)) (diagonal_append h n f)).symm

private theorem normalized :
    (((TensorProduct.lid k D).toLinearMap.comp ((counit h n).toLinearMap.rTensor D)).lTensor D)
      (associator h n).val = 1 := by
  rw [associator_val, Algebra.TensorProduct.one_def, ← sum_basis_one h n]
  simp [CompleteOrthogonalIdempotents.diagonal_apply, Fintype.sum_prod_type, tripleArrow,
    counit_basis, ite_smul, apply_ite, n.middle, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]

/-- The normalized DPR data form a quasi-bialgebra on the associative algebra D^ω(G).
Its coproduct splits each flux and its associator acts on (a,b,c) by ω(a,b,c)⁻¹. -/
def quasiBialgebra : QuasiBialgebra k D where
  delta := coproduct h n
  counit := counit h n
  associator := associator h n
  quasi_coassoc := quasi_coassoc h n
  pentagon := by exact pentagon h n
  counit_left := counit_left h n
  counit_right := counit_right h n
  normalized := by exact normalized h n

end CatLib.TwistedDouble
