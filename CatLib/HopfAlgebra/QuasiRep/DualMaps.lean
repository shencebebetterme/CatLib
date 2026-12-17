/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:45:14 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Monoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.DualAction
public import Mathlib.LinearAlgebra.Coevaluation

/-! # Evaluation and coevaluation for a quasi-antipode (EGNO (5.27))

The dual representation uses the same contragredient action as for a Hopf
algebra. The two extra elements α and β modify the pairing and copairing.
Neither element needs to be a unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiAntipode

open CategoryTheory MonoidalCategory QuasiBialgebra
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
  {Q : QuasiBialgebra k H} (s : QuasiAntipode Q) (X : FiniteModuleRep k H)

set_option backward.isDefEq.respectTransparency false

local notation "S₀" => unopAntipode s.S
local notation "D" => Module.Dual k X.V

@[simp] theorem unop_one : S₀ 1 = 1 :=
  congrArg MulOpposite.unop (map_one s.S)

theorem unop_mul (a b : H) : S₀ (a * b) = S₀ b * S₀ a :=
  congrArg MulOpposite.unop (map_mul s.S a b)

/-- EGNO's left dual representation, using the transpose of the antipode action. -/
def dual : FiniteModuleRep k H :=
  X.dualOf S₀ s.unop_one s.unop_mul

@[simp] theorem dual_ρ_apply (a : H) (φ : D) (x : X.V) :
    (show D from (s.dual X).ρ a φ) x = φ (X.ρ (S₀ a) x) := rfl

/-- Evaluation first acts by α on the vector. -/
def evaluation : D ⊗[k] X.V →ₗ[k] k :=
  contractLeft k X.V ∘ₗ (X.ρ s.α).lTensor D

@[simp] theorem evaluation_tmul (φ : D) (x : X.V) :
    s.evaluation X (φ ⊗ₜ[k] x) = φ (X.ρ s.α x) := rfl

/-- Coevaluation acts by β on the vector factor of the canonical tensor. -/
def coevaluationMap : k →ₗ[k] X.V ⊗[k] D :=
  (X.ρ s.β).rTensor D ∘ₗ coevaluation k X.V

/-- The canonical identification sending a vector and functional to a rank-one operator. -/
def tensorEnd : X.V ⊗[k] D ≃ₗ[k] Module.End k X.V :=
  (TensorProduct.comm k _ _).trans (dualTensorHomEquiv k X.V X.V)

@[simp] theorem tensorEnd_tmul (x : X.V) (φ : D) (y : X.V) :
    tensorEnd X (x ⊗ₜ[k] φ) y = φ y • x := rfl

/-- The coevaluation tensor represents the action of β. -/
theorem tensorEnd_coevaluation :
    tensorEnd X (s.coevaluationMap X 1) = X.ρ s.β := by
  apply LinearMap.ext
  intro x
  unfold coevaluationMap
  rw [LinearMap.comp_apply, coevaluation_apply_one, map_sum, map_sum, LinearMap.sum_apply]
  let B := Module.Basis.ofVectorSpace k X.V
  have h := congrArg (X.ρ s.β) (B.sum_repr x)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

private theorem contract_action (φ : D) (x : X.V) :
    s.evaluation X ∘ₗ TensorProduct.map ((s.dual X).eval φ) (X.eval x) =
      φ ∘ₗ X.eval x ∘ₗ contract S₀ (LinearMap.mulLeft k s.α) := by
  refine TensorProduct.ext' fun a b => ?_
  change φ (X.ρ (S₀ a) (X.ρ s.α (X.ρ b x))) = φ (X.ρ (S₀ a * (s.α * b)) x)
  rw [map_mul, map_mul]
  rfl

/-- The first equation in (5.27) makes the pairing an intertwiner. -/
theorem dualEvaluation_comm (a : H) (t : D ⊗[k] X.V) :
    s.evaluation X ((Q.tensor (s.dual X) X).ρ a t) = Q.unit.ρ a (s.evaluation X t) := by
  suffices h : s.evaluation X ∘ₗ (Q.tensor (s.dual X) X).ρ a =
      Q.unit.ρ a ∘ₗ s.evaluation X from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun (φ : D) x => ?_
  refine (congrArg (s.evaluation X) (Q.tensor_ρ_apply_tmul (s.dual X) X a φ x)).trans ?_
  refine (LinearMap.congr_fun (s.contract_action X φ x) (Q.delta a)).trans ?_
  change φ (X.ρ (contract S₀ (LinearMap.mulLeft k s.α) (Q.delta a)) x) = _
  rw [s.eval_identity, map_smul, LinearMap.smul_apply, map_smul]
  rfl

private theorem tensorEnd_action (a b : H) (p : X.V ⊗[k] D) (x : X.V) :
    tensorEnd X (X.tensorAction (s.dual X) (a ⊗ₜ[k] b) p) x =
      X.ρ a (tensorEnd X p (X.ρ (S₀ b) x)) := by
  induction p using TensorProduct.inductionOn with
  | tmul v φ =>
    change φ (X.ρ (S₀ b) x) • X.ρ a v = X.ρ a (φ (X.ρ (S₀ b) x) • v)
    rw [map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

private theorem coevaluation_action (p : H ⊗[k] H) :
    tensorEnd X (X.tensorAction (s.dual X) p (s.coevaluationMap X 1)) =
      X.ρ (contract (LinearMap.mulRight k s.β) S₀ p) := by
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    apply LinearMap.ext
    intro x
    rw [tensorEnd_action, tensorEnd_coevaluation]
    change _ = X.ρ (a * s.β * S₀ b) x
    rw [map_mul, map_mul]
    rfl
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add, map_add]

/-- The second equation in (5.27) makes the copairing an intertwiner. -/
theorem dualCoevaluation_comm (a : H) (r : k) :
    s.coevaluationMap X (Q.unit.ρ a r) =
      (Q.tensor X (s.dual X)).ρ a (s.coevaluationMap X r) := by
  suffices h : s.coevaluationMap X ∘ₗ Q.unit.ρ a =
      (Q.tensor X (s.dual X)).ρ a ∘ₗ s.coevaluationMap X from LinearMap.congr_fun h r
  apply LinearMap.ext_ring
  apply (tensorEnd X).injective
  change tensorEnd X (s.coevaluationMap X (Q.counit a * 1)) =
    tensorEnd X (X.tensorAction (s.dual X) (Q.delta a) (s.coevaluationMap X 1))
  rw [coevaluation_action, s.coeval_identity, ← smul_eq_mul, map_smul, map_smul,
    tensorEnd_coevaluation, map_smul]

/-- The pairing as a morphism of representations. -/
def dualEvaluation : Q.tensor (s.dual X) X ⟶ Q.unit :=
  ⟨ModuleCat.ofHom (s.evaluation X), s.dualEvaluation_comm X⟩

/-- The copairing as a morphism of representations. -/
def dualCoevaluation : Q.unit ⟶ Q.tensor X (s.dual X) :=
  ⟨ModuleCat.ofHom (s.coevaluationMap X), s.dualCoevaluation_comm X⟩

@[simp] theorem dualEvaluation_apply (φ : D) (x : X.V) :
    (s.dualEvaluation X).hom.hom (φ ⊗ₜ[k] x) = φ (X.ρ s.α x) := rfl

@[simp] theorem dualCoevaluation_apply (r : k) :
    (s.dualCoevaluation X).hom.hom r = (X.ρ s.β).rTensor D (coevaluation k X.V r) := rfl

end CatLib.QuasiAntipode
