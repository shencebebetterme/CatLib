/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The two quantum traces of an isomorphism from an object to its double dual: values.
-/
public import CatLib.TensorCategory.RibbonSpherical
public import CatLib.TensorCategory.SplittingFamily.Properties
public import CatLib.TensorCategory.TwistedPairing.Properties
public import CatLib.TensorCategory.VecRibbon

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # The two quantum traces of an isomorphism to the double dual -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section QuantumTrace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

omit [Field k] in
/-- The quantum trace of the dual of a morphism `g : Xᘁᘁ ⟶ X` is the loop
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` closed by the coevaluation of `Xᘁ` and the evaluation of `X`. -/
theorem quantumTrace_rightAdjointMate {X : C} (g : ((Xᘁ : C)ᘁ : C) ⟶ X) :
    quantumTraceToDoubleDual (gᘁ) = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := by
  unfold quantumTraceToDoubleDual leftQuantumTrace
  rw [rightAdjointMate_comp_evaluation]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The quantum trace is linear in the morphism. -/
theorem quantumTrace_smul (c : k) {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceToDoubleDual (c • a) = c • quantumTraceToDoubleDual a := by
  unfold quantumTraceToDoubleDual leftQuantumTrace
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end QuantumTrace

section Ribbon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Let `θ` be a ribbon structure on a linear braided category with duals whose unit object has
the scalars as endomorphisms, and let `X` be an object whose endomorphisms are the scalars. For
every isomorphism `ψ : X ≅ Xᘁᘁ` the product of the quantum traces of `ψ` and of the dual of
`ψ⁻¹` is the square of the dimension of `X`. -/
theorem IsRibbon.endScalar_quantumTrace_mul_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) =
      endScalar k (ribbonDim θ X) ^ 2 := by
  -- the isomorphism `u_X ∘ θ_X`
  let ψ₀ : X ≅ ((Xᘁ : C)ᘁ : C) := ChosenPivotal.isoOfLeftDualPairing (twistedPairing θ X)
  have hψ₀ : θ.hom.app X ≫ (drinfeldIso X).hom = ψ₀.hom := twist_comp_drinfeldMorphism θ X
  -- its two quantum traces are the dimension of `X`
  have hplus : quantumTraceToDoubleDual ψ₀.hom = ribbonDim θ X := by
    rw [← hψ₀]
    unfold ribbonDim ribbonTrace
    rw [Category.id_comp]
  have hminus : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ₀.inv ≫ ε_ X (Xᘁ : C) =
      ribbonDim θ X := by
    rw [← h.leftTrace_id X, ← Category.assoc]
    change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁
      (rightDualIso (twistedPairing θ X) HasRightDual.exact).inv) ≫ ε_ X (Xᘁ : C) = _
    rw [ChosenPivotal.coevaluation_comp_whiskerLeft_rightDualIso_inv]
    unfold Pivotal.leftTrace
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  -- `ψ` is a scalar multiple of `ψ₀`
  set c : k := endScalar k (ψ.hom ≫ ψ₀.inv) with hc
  have hcid : c • 𝟙 X = ψ.hom ≫ ψ₀.inv := endScalar_smul_id_eq hX _
  have hhom : ψ.hom = c • ψ₀.hom := by
    rw [← Category.id_comp ψ₀.hom, ← Linear.smul_comp, hcid, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hhom
    have : 𝟙 X = 0 := by rw [← ψ.hom_inv_id, hhom, Limits.zero_comp]
    exact id_ne_zero_of_bijective_algebraMap hX this
  have hinv : ψ.inv = c⁻¹ • ψ₀.inv := by
    have h1 : ψ₀.inv = c • ψ.inv := by
      have : ψ₀.inv ≫ ψ.hom = c • 𝟙 _ := by
        rw [hhom, Linear.comp_smul, Iso.inv_hom_id]
      calc ψ₀.inv = (ψ₀.inv ≫ ψ.hom) ≫ ψ.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = c • ψ.inv := by rw [this, Linear.smul_comp, Category.id_comp]
    rw [h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [quantumTrace_rightAdjointMate, hhom, hinv, quantumTrace_smul, hplus,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hminus,
    endScalar_smul, endScalar_smul]
  field_simp

end Ribbon

end CatLib.TensorCategory
