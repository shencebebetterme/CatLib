/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:54 +08:00
-/
module

public import CatLib.LinearAlgebra.YangBaxter.Adjacent
public import CatLib.LinearAlgebra.YangBaxter.GenericVermaCommute
public import CatLib.HopfAlgebra.Quantum.SL2.VermaSubmodules
public import CatLib.HopfAlgebra.Quantum.SL2.VermaTensor
public import CatLib.HopfAlgebra.Representation.Adjacent

/-! # The normalized braiding of Verma modules in all degrees -/

@[expose] public section
noncomputable section
open scoped TensorProduct
open TensorProduct CatLib.YangBaxter CatLib.ArtinBraid

namespace CatLib.QuantumSL2.Verma

variable {k : Type*} [Field k] (q s : kˣ)
local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)
local notation "V" => (ℕ →₀ k)

/-- Coefficients of the truncated exponential series on a basis vector Fᵃv. -/
def gamma (a : ℕ) : ℕ → k
  | 0 => 1
  | n+1 => gamma a n * Q^n * raiseScalar q s (a-n) /
    (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k))

@[simp] theorem gamma_zero (a : ℕ) : gamma q s a 0 = 1 := rfl

variable {q} (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

include hq in
theorem gamma_step (a n : ℕ) :
    gamma q s a (n+1) * (((q ^ ((n : ℤ) + 1) : kˣ) : k) -
      ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
      gamma q s a n * Q^n * raiseScalar q s (a-n) :=
  div_mul_cancel₀ _ (zpow_sub_zpow_neg_ne_zero hq n)

variable (q)

def vermaBasis (k : Type*) [Field k] : Module.Basis ℕ k (ℕ →₀ k) := Finsupp.basisSingleOne

@[simp] theorem vermaBasis_apply (j : ℕ) : vermaBasis k j = v k j := rfl

/-- The normalized R-matrix including the flip. -/
def braiding : Module.End k (V ⊗[k] V) :=
  ((vermaBasis k).tensorProduct (vermaBasis k)).constr k fun p =>
    ∑ n ∈ Finset.range (p.1+1),
      (((s⁻¹ : kˣ) : k) ^ (p.1+p.2) * Q ^ (2 * (p.1-n) * (p.2+n)) * gamma q s p.1 n) •
        (v k (p.2+n) ⊗ₜ[k] v k (p.1-n))

theorem braiding_v (a c : ℕ) :
    braiding q s (v k a ⊗ₜ[k] v k c) = ∑ n ∈ Finset.range (a + 1),
      (((s⁻¹ : kˣ) : k) ^ (a + c) * Q ^ (2 * (a - n) * (c + n)) * gamma q s a n) •
        (v k (c+n) ⊗ₜ[k] v k (a-n)) := by
  simpa only [braiding, Module.Basis.tensorProduct_apply,vermaBasis_apply] using ((vermaBasis k).tensorProduct (vermaBasis k)).constr_basis k
    (fun p => ∑ n ∈ Finset.range (p.1+1),
      (((s⁻¹ : kˣ) : k) ^ (p.1+p.2) * Q ^ (2 * (p.1-n) * (p.2+n)) * gamma q s p.1 n) •
        (v k (p.2+n) ⊗ₜ[k] v k (p.1-n))) (a,c)

theorem braiding_isUnit : IsUnit (braiding q s) :=
  (Module.End.isUnit_iff _).mpr (bijective_genericVerma (q := q) (s := s)
    (gamma_zero q s) (vermaBasis k) _ (braiding_v q s))

variable {q}

include hq in
theorem yangBaxter_braiding :
    (TensorProduct.assoc k V V V).conj ((braiding q s).rTensor V) * (braiding q s).lTensor V *
        (TensorProduct.assoc k V V V).conj ((braiding q s).rTensor V) =
      (braiding q s).lTensor V * (TensorProduct.assoc k V V V).conj ((braiding q s).rTensor V) *
        (braiding q s).lTensor V :=
  yangBaxter_genericVerma (gamma_zero q s) (gamma_step s hq) hq (vermaBasis k)
    (braiding q s) (braiding_v q s)

/-- The Artin action on the entire tensor power. -/
def braid (n : ℕ) : GroupOn n →* (Module.End k (Tensor k n))ˣ :=
  TensorPower.braidAction (braiding q s) (braiding_isUnit q s) (yangBaxter_braiding s hq) n

@[simp] theorem braid_σ (n : ℕ) (i : Fin (n-1)) :
    (braid s hq n (GroupOn.σ i)).val = TensorPower.adjacentOperator k V n i (braiding q s) :=
  TensorPower.braidAction_σ _ _ _ _ _

open QuantumSL2Generator Hopf

theorem raiseCoeff_eq_raiseScalar (m : ℕ) :
    raiseCoeff q s m = ((d⁻¹)^2) * raiseScalar q s m := by
  cases m with
  | zero => simp [raiseScalar]
  | succ m =>
    rw [raiseScalar_eq]
    simp only [raiseCoeff, quantumInteger, zpow_neg, zpow_natCast, Nat.add_sub_cancel,
      Units.val_inv_eq_inv_val, ← inv_pow, div_eq_mul_inv]
    have hq := mul_inv_cancel₀ q.ne_zero
    rw [pow_succ,pow_succ]
    ring_nf
    grobner

include hq in
/-- Equivariance of the normalized braiding for the quantum group generators. -/
theorem braiding_intertwines :
    IsRepHom (tensorRep (rep q s) (rep q s)) (tensorRep (rep q s) (rep q s)) (braiding q s) := by
  apply isRepHom_of_adjoin_eq_top (adjoin_range_gen q)
  rintro _ ⟨i,rfl⟩
  cases i with
  | E =>
    rw [tensorRep_of_comul_eq _ _ (g := gen q K) (comul_gen q E),rep_gen,rep_gen]
    refine LinearMap.ext (genericVerma_commute_raise (vermaBasis k) (braiding q s)
      (gamma_zero q s) (gamma_step s hq) (braiding_v q s) hq _ _ (d⁻¹^2) ?_ ?_)
    · intro m; rw [vermaBasis_apply, generator_E,raiseCoeff_eq_raiseScalar];rfl
    · intro m; simp
  | F =>
    rw [tensorRep_apply, comul_gen, delta, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
      Module.endTensorEndAlgHom_apply, map_one,rep_gen,rep_gen]
    exact LinearMap.ext (genericVerma_commute_lower (vermaBasis k) (braiding q s)
      (gamma_zero q s) (gamma_step s hq) (braiding_v q s) hq _ _
      (generator_F q s) (fun m => by simp))
  | K =>
    rw [tensorRep_apply, comul_gen, delta, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply,rep_gen]
    refine LinearMap.ext (genericVerma_commute_diagonal (q := q) (s := s)
      (γ := gamma q s) (vermaBasis k) (braiding q s) (braiding_v q s) _
      (fun m => S * Q⁻¹^(2*m)) (generator_K q s) ?_)
    intro a c n hn
    rw [mul_mul_mul_comm, mul_mul_mul_comm S _ S _, ← pow_add, ← pow_add,
      show 2 * (c+n)+2*(a-n) = 2*a+2*c by omega]
  | Kinv =>
    rw [tensorRep_apply, comul_gen, delta, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply,rep_gen]
    refine LinearMap.ext (genericVerma_commute_diagonal (q := q) (s := s)
      (γ := gamma q s) (vermaBasis k) (braiding q s) (braiding_v q s) _
      (fun m => S⁻¹ * Q^(2*m)) (generator_Kinv q s) ?_)
    intro a c n hn
    rw [mul_mul_mul_comm, mul_mul_mul_comm S⁻¹ _ S⁻¹ _, ← pow_add, ← pow_add,
      show 2 * (c+n)+2*(a-n) = 2*a+2*c by omega]

theorem braid_intertwines {n : ℕ} (g : GroupOn n) :
    IsRepHom (tensorPowerRep (rep q s) n) (tensorPowerRep (rep q s) n) (braid s hq n g).val := by
  intro x
  apply LinearMap.ext
  exact fun z => (intertwines_of_generator (braid s hq n) (braid s hq n)
    (tensorPowerRep (rep q s) n x) (fun i y => by
      change tensorPowerRep (rep q s) n x ((braid s hq n (GroupOn.σ i)).val y) =
        (braid s hq n (GroupOn.σ i)).val (tensorPowerRep (rep q s) n x y)
      rw [braid_σ]
      exact ((braiding_intertwines s hq).adjacentOperator i).apply x y |>.symm) g z).symm

end CatLib.QuantumSL2.Verma
end
