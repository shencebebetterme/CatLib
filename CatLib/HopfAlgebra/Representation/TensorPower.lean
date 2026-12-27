/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Representation.Properties
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Primitive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! # Tensor powers of a bialgebra representation

A skew primitive supported between two group-like elements acts on one site
at a time, with one group-like element acting on each side. -/

@[expose] public section
open scoped TensorProduct

namespace Hopf

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] (ρ : A →ₐ[R] Module.End R V) {n : ℕ}

/-- The splitting of the last factor of a tensor power. -/
noncomputable def lastFactorEquiv (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]
    (n : ℕ) : (⨂[R]^n V) ⊗[R] V ≃ₗ[R] ⨂[R]^(n + 1) V :=
  (TensorProduct.congr (LinearEquiv.refl R _)
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm).trans TensorPower.mulEquiv

/-- The `n`-th tensor power of a representation `ρ` of a bialgebra: `a` acts on `V^{⊗n}` as the
image of the iterated coproduct of `a` under `ρ^{⊗n}`. It is defined by recursion: `V^{⊗0}` is the
ground ring with the action of the counit, and `V^{⊗(n+1)}` is `V^{⊗n} ⊗ V` with the tensor
product of the action on `V^{⊗n}` and `ρ`.

See more: standard textbooks
Convention: the iterated coproduct is `Δ^{(0)} = ε`, `Δ^{(n+1)} = (Δ^{(n)} ⊗ id) ∘ Δ`, which by coassociativity is any other bracketing; tensor factors are numbered from 0, from the left. -/
noncomputable def tensorPowerRep (ρ : A →ₐ[R] Module.End R V) :
    (n : ℕ) → A →ₐ[R] Module.End R (⨂[R]^n V)
  | 0 =>
    (LinearEquiv.conjAlgEquiv R (PiTensorProduct.isEmptyEquiv (Fin 0)).symm).toAlgHom.comp
      (trivialRep R A)
  | n + 1 =>
    (LinearEquiv.conjAlgEquiv R
        (lastFactorEquiv R V n)).toAlgHom.comp
      (tensorRep (tensorPowerRep ρ n) ρ)

/-- The splitting puts the vector last. -/
theorem lastFactorEquiv_tmul (f : Fin n → V) (v : V) :
    lastFactorEquiv R V n (PiTensorProduct.tprod R f ⊗ₜ[R] v) =
      PiTensorProduct.tprod R (Fin.snoc f v) := by
  have h : (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm v =
      (PiTensorProduct.tprod R (fun _ => v) : ⨂[R]^1 V) := by
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rw [lastFactorEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, h,
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, Fin.append_right_eq_snoc]

/-- The action on one more factor. -/
theorem tensorPowerRep_succ_apply (a : A) (f : Fin n → V) (v : V) :
    tensorPowerRep ρ (n + 1) a (PiTensorProduct.tprod R (Fin.snoc f v)) =
      lastFactorEquiv R V n
        (tensorRep (tensorPowerRep ρ n) ρ a (PiTensorProduct.tprod R f ⊗ₜ[R] v)) := by
  rw [← lastFactorEquiv_tmul]
  simp [tensorPowerRep, lastFactorEquiv, LinearEquiv.conjAlgEquiv_apply]

/-- The action on no factor is by the counit. -/
theorem tensorPowerRep_zero_apply (a : A) (f : Fin 0 → V) :
    tensorPowerRep ρ 0 a (PiTensorProduct.tprod R f) =
      Bialgebra.counitAlgHom R A a • PiTensorProduct.tprod R f := by
  have h : (PiTensorProduct.tprod R f : ⨂[R]^0 V) =
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1 :=
    (LinearEquiv.eq_symm_apply _).2 (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) f)
  rw [h]
  simp [tensorPowerRep, trivialRep, LinearEquiv.conjAlgEquiv_apply]

/-- A group-like element acts in every factor. -/
theorem tensorPowerRep_eq_map {g : A} (hg : IsGroupLikeElem R g) :
    tensorPowerRep ρ n g = PiTensorProduct.map fun _ : Fin n => ρ g := by
  have hε : Bialgebra.counitAlgHom R A g = 1 := hg.counit_eq_one
  have hΔ : Bialgebra.comulAlgHom R A g = g ⊗ₜ[R] g := hg.comul_eq_tmul_self
  induction n with
  | zero =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_zero_apply, hε, one_smul,
      PiTensorProduct.map_tprod]
    congr 1
    exact funext fun i => i.elim0
  | succ n ih =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    induction f using Fin.snocCases with
    | _ f v =>
      simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_succ_apply, tensorRep,
        AlgHom.comp_apply, hΔ, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, ih,
        PiTensorProduct.map_tprod, lastFactorEquiv_tmul]
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp

/-- Skew primitives on pure tensors, with a general group-like left factor. -/
theorem tensorPowerRep_skew_tprod {x g h : A} (hx : Coalgebra.IsSkewPrimitiveElem R g h x)
    (hg : IsGroupLikeElem R g) (f : Fin n → V) :
    tensorPowerRep ρ n x (PiTensorProduct.tprod R f) = ∑ m : Fin n, PiTensorProduct.tprod R
      fun j => if j < m then ρ g (f j) else if j = m then ρ x (f j) else ρ h (f j) := by
  have hyε : Bialgebra.counitAlgHom R A x = 0 := hx.counit_eq_zero
  have hyΔ : Bialgebra.comulAlgHom R A x = x ⊗ₜ[R] h + g ⊗ₜ[R] x :=
    hx.comul_eq_tmul_add_tmul.trans (add_comm _ _)
  induction n with
  | zero => simp [tensorPowerRep_zero_apply, hyε]
  | succ n ih =>
    induction f using Fin.snocCases with
    | _ f v =>
      simp only [tensorPowerRep_succ_apply, tensorRep, AlgHom.comp_apply, hyΔ, map_add,
        Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, ih,
        tensorPowerRep_eq_map ρ hg, PiTensorProduct.map_tprod,
        TensorProduct.sum_tmul, map_sum, lastFactorEquiv_tmul]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [(Fin.castSucc_lt_last m).not_gt, (Fin.castSucc_lt_last m).ne']
        · intro j
          simp
      · congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.castSucc_lt_last]

/-- The skew-primitive action as a sum of tensor products of linear maps. -/
theorem tensorPowerRep_eq_sum {x g h : A} (hx : Coalgebra.IsSkewPrimitiveElem R g h x)
    (hg : IsGroupLikeElem R g) :
    tensorPowerRep ρ n x = ∑ m : Fin n, PiTensorProduct.map
      fun j => if j < m then ρ g else if j = m then ρ x else ρ h := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_skew_tprod ρ hx hg,
    LinearMap.sum_apply, PiTensorProduct.map_tprod]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (funext fun j => ?_)
  split_ifs <;> rfl

end Hopf
