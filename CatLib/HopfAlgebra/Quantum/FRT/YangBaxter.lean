/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The quantum Yang–Baxter equation in a basis

The equation on a tensor cube is equivalent to its coefficient
identities. Inverting an invertible solution and exchanging its two
legs preserves these identities.
-/

@[expose] public section
namespace CatLib
universe u
section

open TensorProduct

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- The quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for an endomorphism `R` of
`V ⊗ V`, in the endomorphisms of `(V ⊗ V) ⊗ V`. Here `R₁₂` is `R ⊗ id`, `R₂₃` is `id ⊗ R` and
`R₁₃` is `R₁₂` with the second and third factors exchanged.

-/
def IsQuantumYangBaxter (R : Module.End k (V ⊗[k] V)) : Prop :=
  let R₁₂ : Module.End k (V ⊗[k] V ⊗[k] V) := R.rTensor V
  let R₂₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)
  let R₁₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.rightComm k V V V).conj R₁₂
  R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂

end

open Matrix
open scoped Kronecker


namespace FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The quantum Yang–Baxter equation, entry by entry. -/
def IsQYBE (R : Matrix (ι × ι) (ι × ι) k) : Prop :=
  ∀ i j c m n e : ι,
    ∑ a, ∑ b, ∑ d, R (i, j) (a, b) * R (a, c) (m, d) * R (b, d) (n, e) =
      ∑ a, ∑ b, ∑ d, R (j, c) (b, d) * R (i, d) (a, e) * R (a, b) (m, n)

/-- The matrix acting as `R` on two of three factors, as an algebra homomorphism; the bijection
tells which. -/
private noncomputable def leg (e : (ι × ι) × ι ≃ ι × ι × ι)
    (R : Matrix (ι × ι) (ι × ι) k) : Matrix (ι × ι × ι) (ι × ι × ι) k :=
  reindexAlgEquiv k k e (R ⊗ₖ (1 : Matrix ι ι k))

/-- Placing on two legs is multiplicative. -/
private theorem leg_mul (e : (ι × ι) × ι ≃ ι × ι × ι) (R S : Matrix (ι × ι) (ι × ι) k) :
    leg e (R * S) = leg e R * leg e S := by
  simp [leg, ← mul_kronecker_mul]

/-- Placing one on two legs gives one. -/
private theorem leg_one (e : (ι × ι) × ι ≃ ι × ι × ι) :
    leg e (1 : Matrix (ι × ι) (ι × ι) k) = 1 := by
  simp [leg]

variable (ι) in
private def e12 : (ι × ι) × ι ≃ ι × ι × ι := Equiv.prodAssoc ι ι ι

variable (ι) in
private def e13 : (ι × ι) × ι ≃ ι × ι × ι where
  toFun p := (p.1.1, p.2, p.1.2)
  invFun p := ((p.1, p.2.2), p.2.1)

variable (ι) in
private def e23 : (ι × ι) × ι ≃ ι × ι × ι where
  toFun p := (p.2, p.1.1, p.1.2)
  invFun p := ((p.2.1, p.2.2), p.1)

/-- The equation as an equality of matrix products. -/
private theorem isQYBE_iff (R : Matrix (ι × ι) (ι × ι) k) :
    IsQYBE R ↔ leg (e12 ι) R * leg (e13 ι) R * leg (e23 ι) R =
      leg (e23 ι) R * leg (e13 ι) R * leg (e12 ι) R := by
  have l : ∀ i j c m n e, (leg (e12 ι) R * leg (e13 ι) R * leg (e23 ι) R) (i, j, c) (m, n, e) =
      ∑ a, ∑ b, ∑ d, R (i, j) (a, b) * R (a, c) (m, d) * R (b, d) (n, e) := by
    intro i j c m n e
    simp [leg, e12, e13, e23, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have r : ∀ i j c m n e, (leg (e23 ι) R * leg (e13 ι) R * leg (e12 ι) R) (i, j, c) (m, n, e) =
      ∑ a, ∑ b, ∑ d, R (j, c) (b, d) * R (i, d) (a, e) * R (a, b) (m, n) := by
    intro i j c m n e
    simp [leg, e12, e13, e23, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Finset.sum_mul]
  constructor
  · intro h
    ext ⟨i, j, c⟩ ⟨m, n, e⟩
    rw [l, r]
    exact h i j c m n e
  · intro h i j c m n e
    rw [← l, ← r, h]

/-- The inverse with both pairs of indices exchanged is again a solution. -/
theorem IsQYBE.swap_inverse {R S : Matrix (ι × ι) (ι × ι) k} (h : IsQYBE R) (hRS : R * S = 1)
    (hSR : S * R = 1) :
    IsQYBE (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) := by
  rw [isQYBE_iff] at h ⊢
  let R' : ∀ _ : (ι × ι) × ι ≃ ι × ι × ι, (Matrix (ι × ι × ι) (ι × ι × ι) k)ˣ := fun e =>
    ⟨leg e R, leg e S, by rw [← leg_mul, hRS, leg_one], by rw [← leg_mul, hSR, leg_one]⟩
  have hu : R' (e12 ι) * R' (e13 ι) * R' (e23 ι) = R' (e23 ι) * R' (e13 ι) * R' (e12 ι) :=
    Units.ext h
  have hi := congrArg (fun u : (Matrix (ι × ι × ι) (ι × ι × ι) k)ˣ => Units.val u⁻¹)
    hu
  simp only [_root_.mul_inv_rev, Units.val_mul] at hi
  simp only [R', Units.inv_mk] at hi
  let σ : ι × ι × ι ≃ ι × ι × ι :=
    { toFun := fun p => (p.2.2, p.2.1, p.1), invFun := fun p => (p.2.2, p.2.1, p.1) }
  have hs := congrArg (reindexAlgEquiv k k σ) hi
  simp only [map_mul, ← mul_assoc] at hs
  have t : ∀ e e' : (ι × ι) × ι ≃ ι × ι × ι, (∀ a b c, σ (e ((a, b), c)) = e' ((b, a), c)) →
      reindexAlgEquiv k k σ (leg e S) =
        leg e' (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) := by
    intro e e' he
    ext p q
    obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := e'.surjective p
    obtain ⟨⟨⟨a', b'⟩, c'⟩, rfl⟩ := e'.surjective q
    have i₁ : e.symm (σ.symm (e' ((a, b), c))) = ((b, a), c) := by
      rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have i₂ : e.symm (σ.symm (e' ((a', b'), c'))) = ((b', a'), c') := by
      rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [leg, i₁, i₂]
  rw [t (e23 ι) (e12 ι) (fun _ _ _ => rfl), t (e13 ι) (e13 ι) (fun _ _ _ => rfl),
    t (e12 ι) (e23 ι) (fun _ _ _ => rfl)] at hs
  exact hs

end FRT

open TensorProduct Module


namespace FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*}
  [AddCommGroup V] [Module k V]

/-- The matrix of a solution of the quantum Yang–Baxter equation solves it in coordinates. -/
theorem IsQYBE.of_isQuantumYangBaxter (b : Basis ι k V) {R : Module.End k (V ⊗[k] V)}
    (hR : IsQuantumYangBaxter R) :
    IsQYBE (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R) := by
  set e := b.tensorProduct b with he
  set M := LinearMap.toMatrix e e R with hM
  have hR' : ∀ a c, R (b a ⊗ₜ b c) = ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y) := fun a c => by
    rw [← Basis.tensorProduct_apply, ← Fintype.sum_prod_type', ← he]
    refine (e.sum_repr _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [hM, LinearMap.toMatrix_apply, he, Basis.tensorProduct_apply', Basis.tensorProduct_apply]
  let R₁₂ : Module.End k (V ⊗[k] V ⊗[k] V) := R.rTensor V
  let R₂₃ : Module.End k (V ⊗[k] V ⊗[k] V) :=
    (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)
  let R₁₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.rightComm k V V V).conj R₁₂
  have h12 : ∀ a c d, R₁₂ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y ⊗ₜ[k] b d) := fun a c d => by
    simp only [R₁₂, LinearMap.rTensor_tmul, hR', sum_tmul, smul_tmul']
  have h23 : ∀ a c d, R₂₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ y, ∑ z, M (y, z) (c, d) • (b a ⊗ₜ[k] b y ⊗ₜ[k] b z) := fun a c d => by
    simp [R₂₃, LinearEquiv.conj_apply, hR', tmul_sum, tmul_smul, map_sum, map_smul]
  have h13 : ∀ a c d, R₁₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ z, M (x, z) (a, d) • (b x ⊗ₜ[k] b c ⊗ₜ[k] b z) := fun a c d => by
    simp [R₁₃, R₁₂, LinearEquiv.conj_apply, hR', sum_tmul, ← smul_tmul', map_sum, map_smul]
  intro i j c m n p
  have key := congrArg ((e.tensorProduct b).coord ((i, j), c))
    (LinearMap.congr_fun (show R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂ from hR)
      (b m ⊗ₜ b n ⊗ₜ b p))
  simp only [Module.End.mul_apply, h12, h23, h13, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Basis.coord_apply, he, Basis.tensorProduct_repr_tmul_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun b₀ _ => Finset.sum_comm)).trans ?_
  refine Eq.trans ?_ (key.trans ?_) <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- A solution in coordinates gives a solution of the quantum Yang–Baxter equation. -/
theorem IsQYBE.isQuantumYangBaxter (b : Basis ι k V) {M : Matrix (ι × ι) (ι × ι) k}
    (h : IsQYBE M) :
    IsQuantumYangBaxter (Matrix.toLin (b.tensorProduct b) (b.tensorProduct b) M) := by
  set e := b.tensorProduct b with he
  set R := Matrix.toLin e e M with hR
  have hR' : ∀ a c, R (b a ⊗ₜ b c) = ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y) := fun a c => by
    rw [← Basis.tensorProduct_apply, ← he, hR, Matrix.toLin_self, Fintype.sum_prod_type]
    simp only [he, Basis.tensorProduct_apply]
  let R₁₂ : Module.End k (V ⊗[k] V ⊗[k] V) := R.rTensor V
  let R₂₃ : Module.End k (V ⊗[k] V ⊗[k] V) :=
    (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)
  let R₁₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.rightComm k V V V).conj R₁₂
  have h12 : ∀ a c d, R₁₂ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y ⊗ₜ[k] b d) := fun a c d => by
    simp only [R₁₂, LinearMap.rTensor_tmul, hR', sum_tmul, smul_tmul']
  have h23 : ∀ a c d, R₂₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ y, ∑ z, M (y, z) (c, d) • (b a ⊗ₜ[k] b y ⊗ₜ[k] b z) := fun a c d => by
    simp [R₂₃, LinearEquiv.conj_apply, hR', tmul_sum, tmul_smul, map_sum, map_smul]
  have h13 : ∀ a c d, R₁₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ z, M (x, z) (a, d) • (b x ⊗ₜ[k] b c ⊗ₜ[k] b z) := fun a c d => by
    simp [R₁₃, R₁₂, LinearEquiv.conj_apply, hR', sum_tmul, ← smul_tmul', map_sum, map_smul]
  show R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂
  refine (e.tensorProduct b).ext fun ⟨⟨m, n⟩, p⟩ => (e.tensorProduct b).ext_elem fun ⟨⟨i, j⟩, c⟩ =>
    ?_
  simp only [Module.End.mul_apply, he, Basis.tensorProduct_apply, h12, h23, h13, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Basis.tensorProduct_repr_tmul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Eq.trans ?_ ((h i j c m n p).trans ?_)
  · refine ((Finset.sum_comm.trans (Finset.sum_congr rfl fun b₀ _ => Finset.sum_comm)).trans ?_).symm
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

end FRT

end CatLib
