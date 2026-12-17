/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:36:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.TensorCategory.Module.FrobeniusRegular

/-! # Cutting the canonical trace along one summand (EGNO 7.21.5)

Given a self-duality of A and a projection onto W, transpose the projection
to obtain an inclusion from a dual of W. Closing the two inclusions in the
two possible orders computes a component of the canonical trace and the
ordinary evaluation of the dual pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

open FusionCenter
attribute [local instance 2000] RightRigidCategory.rightDual

section Rigid
variable {E : Type*} [Category* E] [MonoidalCategory E] [RightRigidCategory E]
  {A W V : E} (e : A ≅ Aᘁ) (a : ExactPairing W V) (i : W ⟶ A) (p : A ⟶ W)

/-- The projection onto W, transposed using the chosen dualities. -/
def transpose : V ⟶ A :=
  (rightDualIso a (HasRightDual.exact (X := W))).hom ≫ pᘁ ≫ e.inv

/-- Evaluation of the transposed projection on its own summand. -/
theorem transpose_eval (hi : i ≫ p = 𝟙 W) :
    (transpose e a p ⊗ₘ i) ≫ e.hom ▷ A ≫ ε_ A (Aᘁ) = a.evaluation' := by
  let d := rightDualIso a (HasRightDual.exact (X := W))
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc]
  have eq : transpose e a p ≫ e.hom = d.hom ≫ pᘁ := by simp [transpose, d]
  rw [eq, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hi, whiskerLeft_id, Category.id_comp]
  exact rightDualIso_evaluation a _

/-- The opposite contraction computes the diagonal quantum trace. -/
theorem trace_transpose :
    (leftQuantumTrace (i ≫ (selfDualLift e).hom ≫ (doubleDual E).map p)).asHom =
      a.coevaluation' ≫ (i ⊗ₘ transpose e a p) ≫ e.hom ▷ A ≫ ε_ A (Aᘁ) := by
  let d := rightDualIso a (HasRightDual.exact (X := W))
  have cup : a.coevaluation' ≫ W ◁ d.hom = η_ W (Wᘁ) :=
    rightDualIso_coevaluation a (HasRightDual.exact (X := W))
  change η_ W (Wᘁ) ≫ (i ≫ (e.hom ≫ e.invᘁ) ≫ (pᘁ)ᘁ) ▷ (Wᘁ : E) ≫ ε_ (Wᘁ) ((Wᘁ)ᘁ) = _
  rw [tensorHom_def', ← cup]
  simp only [transpose, d, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    whiskerLeft_comp]
  rw [← whisker_exchange_assoc (rightAdjointMate e.inv), rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc e.hom, ← whisker_exchange_assoc i,
    ← whisker_exchange_assoc e.hom, ← whisker_exchange_assoc i]

end Rigid


section Scalar
variable (k : Type*) [Field k] {E : Type*} [Category* E] [FusionCategory k E]
  {A W V : E} (e : A ≅ Aᘁ) (a : ExactPairing W V) (b : ExactPairing V W)
  (i : W ⟶ A) (p : A ⟶ W)

/-- Rescale the map on the dual summand. Closing the two coefficient maps
in opposite orders eliminates the unknown normalization scalar. -/
theorem trace_ratio (hi : i ≫ p = 𝟙 W) (j : V ⟶ A)
    (mult : ∀ f : V ⟶ A, ∃ z : k, f = z • j)
    {x y : k} (hy : y ≠ 0)
    (h₁ : a.coevaluation' ≫ (i ⊗ₘ j) ≫ e.hom ▷ A ≫ ε_ A (Aᘁ) = x • 𝟙 (𝟙_ E))
    (h₂ : b.coevaluation' ≫ (j ⊗ₘ i) ≫ e.hom ▷ A ≫ ε_ A (Aᘁ) = y • 𝟙 (𝟙_ E)) :
    quantumDimension k (i ≫ (selfDualLift e).hom ≫ (doubleDual E).map p) =
      pairingTrace k b a / y * x := by
  obtain ⟨z, hz⟩ := mult (transpose e a p)
  have he := transpose_eval e a i p hi
  have hb := pairingTrace_asHom k b a
  rw [← he, hz, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def, Linear.smul_comp, Linear.comp_smul,
    h₂, smul_smul] at hb
  have := FusionCategory.simpleUnit (C := E) k
  have eq : z = pairingTrace k b a / y :=
    (eq_div_iff hy).mpr (smul_left_injective k (id_nonzero (𝟙_ E)) hb)
  rw [← eq, quantumDimension, AlgEquiv.symm_apply_eq]
  apply End.ext
  rw [trace_transpose e a i p, hz, tensorHom_def', MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, ← tensorHom_def', Linear.smul_comp, Linear.comp_smul, h₁, smul_smul]
  change _ = (algebraMap k (End (𝟙_ E)) (z * x)).asHom
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

end Scalar

end CatLib.CanonicalAlgebra
