/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:46:20 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.DualMaps

/-! # The two triangle identities for quasi-antipodes (EGNO (5.28))

Contracting a tensor in a zigzag yields its threefold product, with the
action of the copairing β inserted. The two associators use opposite
orientations, so both equations in (5.28) enter independently.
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

local notation "T₃" => H ⊗[k] (H ⊗[k] H)

/-- Contract the final two factors by the evaluation determined by α. -/
private def contractLast : X.V ⊗[k] (D ⊗[k] X.V) →ₗ[k] X.V :=
  (TensorProduct.rid k X.V).toLinearMap ∘ₗ (s.evaluation X).lTensor X.V

/-- Contract the first two factors by the evaluation determined by α. -/
private def contractFirst : D ⊗[k] (X.V ⊗[k] D) →ₗ[k] D :=
  (TensorProduct.lid k D).toLinearMap ∘ₗ (s.evaluation X).rTensor D ∘ₗ
    (TensorProduct.assoc k D X.V D).symm.toLinearMap

private theorem last_pure (a b c : H) (q : X.V ⊗[k] D) (x : X.V) :
    s.contractLast X (tripleAction X (s.dual X) X (a ⊗ₜ[k] (b ⊗ₜ[k] c))
      (TensorProduct.assoc k X.V D X.V (q ⊗ₜ[k] x))) =
    X.ρ a (tensorEnd X q (X.ρ (S₀ b) (X.ρ s.α (X.ρ c x)))) := by
  induction q using TensorProduct.inductionOn with
  | tmul y φ =>
    change φ (X.ρ (S₀ b) (X.ρ s.α (X.ρ c x))) • X.ρ a y =
      X.ρ a (φ (X.ρ (S₀ b) (X.ρ s.α (X.ρ c x))) • y)
    rw [map_smul]
  | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hp, hq]

private theorem first_pure (a b c : H) (q : X.V ⊗[k] D) (φ : D) (x : X.V) :
    s.contractFirst X (tripleAction (s.dual X) X (s.dual X) (a ⊗ₜ[k] (b ⊗ₜ[k] c))
      (φ ⊗ₜ[k] q)) x =
    φ (X.ρ (S₀ a) (X.ρ s.α (X.ρ b (tensorEnd X q (X.ρ (S₀ c) x))))) := by
  induction q using TensorProduct.inductionOn with
  | tmul y ψ =>
    change φ (X.ρ (S₀ a) (X.ρ s.α (X.ρ b y))) * ψ (X.ρ (S₀ c) x) =
      φ (X.ρ (S₀ a) (X.ρ s.α (X.ρ b (ψ (X.ρ (S₀ c) x) • y))))
    rw [map_smul, map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hp, hq]

private theorem last_contraction (p : T₃) (x : X.V) :
    s.contractLast X (tripleAction X (s.dual X) X p
      (TensorProduct.assoc k X.V D X.V (s.coevaluationMap X 1 ⊗ₜ[k] x))) =
    X.ρ (contractThree (LinearMap.mulRight k s.β) S₀ (LinearMap.mulLeft k s.α) p) x := by
  induction p using TensorProduct.inductionOn with
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | tmul b c =>
      rw [last_pure, tensorEnd_coevaluation, contractThree_tmul]
      change _ = X.ρ (a * s.β * (S₀ b * (s.α * c))) x
      simp only [map_mul, Module.End.mul_apply]
    | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ht, hu]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

private theorem first_contraction (p : T₃) (φ : D) (x : X.V) :
    s.contractFirst X (tripleAction (s.dual X) X (s.dual X) p
      (φ ⊗ₜ[k] s.coevaluationMap X 1)) x =
    φ (X.ρ (contractThree ((LinearMap.mulRight k s.α).comp S₀)
      (LinearMap.mulRight k s.β) S₀ p) x) := by
  induction p using TensorProduct.inductionOn with
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | tmul b c =>
      rw [first_pure, tensorEnd_coevaluation, contractThree_tmul]
      change _ = φ (X.ρ (S₀ a * s.α * (b * s.β * S₀ c)) x)
      simp only [map_mul, Module.End.mul_apply]
    | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ht, hu]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

private theorem coevaluation_smul (r : k) :
    s.coevaluationMap X r = r • s.coevaluationMap X 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The first equation of (5.28) is the triangle on the given representation. -/
theorem evaluation_coevaluation :
    Q.tensorMap (s.dualCoevaluation X) (𝟙 X) ≫ (Q.associatorIso X (s.dual X) X).hom ≫
      Q.tensorMap (𝟙 X) (s.dualEvaluation X) = (Q.leftUnitorIso X).hom ≫ (Q.rightUnitorIso X).inv := by
  refine FiniteModuleRep.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (r : k) (x : X.V) => ?_))
  apply (TensorProduct.rid k X.V).injective
  change s.contractLast X (tripleAction X (s.dual X) X Q.associator.val
    (TensorProduct.assoc k X.V D X.V (s.coevaluationMap X r ⊗ₜ[k] x))) =
    TensorProduct.rid k X.V ((TensorProduct.rid k X.V).symm (r • x))
  rw [LinearEquiv.apply_symm_apply, coevaluation_smul, ← TensorProduct.smul_tmul',
    map_smul, map_smul, map_smul, last_contraction, s.triangle, map_one]
  rfl

/-- The second equation of (5.28) is the triangle on the dual representation. -/
theorem coevaluation_evaluation :
    Q.tensorMap (𝟙 (s.dual X)) (s.dualCoevaluation X) ≫
      (Q.associatorIso (s.dual X) X (s.dual X)).inv ≫ Q.tensorMap (s.dualEvaluation X) (𝟙 (s.dual X)) =
    (Q.rightUnitorIso (s.dual X)).hom ≫ (Q.leftUnitorIso (s.dual X)).inv := by
  refine FiniteModuleRep.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (φ : D) (r : k) => ?_))
  apply (TensorProduct.lid k D).injective
  change s.contractFirst X (tripleAction (s.dual X) X (s.dual X) (Q.associator⁻¹).val
    (φ ⊗ₜ[k] s.coevaluationMap X r)) = TensorProduct.lid k D ((TensorProduct.lid k D).symm (r • φ))
  rw [LinearEquiv.apply_symm_apply, coevaluation_smul, TensorProduct.tmul_smul, map_smul, map_smul]
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply, first_contraction, s.triangle_inv, map_one]
  rfl

end CatLib.QuasiAntipode
