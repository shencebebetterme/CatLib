/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:09:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalDimension
public import CatLib.TensorCategory.Module.CanonicalAlgebraFusion

/-! # Dimension and separability of the canonical algebra in the enveloping category

These forms of EGNO 7.21.18–19 use the canonical algebra and its Frobenius
self-duality constructed from the regular action of the Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite MonObj ModuleInternalHom
open FrobeniusPairing
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] FusionCategory.reverseTensor

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C E : Type (u+1)}
  [Category.{u} C] [Category.{u} E] [FusionCategory k C] [FusionCategory k E]
  (T : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (orbit : exteriorPair k T ⋙ actionRight E (𝟙_ C) ≅ tensor C)

local notation "A" => endAlgebra (fusionWitness (C := E) k (𝟙_ C) (𝟙_ C))

/-- Corrected EGNO 7.21.18 for the actual Frobenius structure on the canonical algebra. -/
theorem fusion_dimensionEnd (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    dimensionEnd (A).X (fusionRegularIso k T orbit) = categoricalDimOfIso k s • 𝟙 (𝟙_ E) := by
  rw [dimensionEnd_eq_trace, FusionCenter.quantumDimension_asHom k]
  exact congrArg (fun x : k => x • 𝟙 (𝟙_ E)) (fusion_dimension k T orbit s)

include orbit in
/-- The characteristic-zero fusion case of corrected EGNO 7.21.19,
including construction of a Frobenius structure. -/
theorem fusion_normalized_frobenius [CharZero k] :
    ∃ d : ComonObj (A).X, @IsFrobeniusAlgebraObject E _ _ (A).X _ d ∧
      IsIso (d.comul ≫ μ[(A).X]) := by
  let := SimpleClass.fintype k C
  let φ := fusionRegularIso k T orbit
  refine ⟨ofRegularIso (A).X φ, isFrobenius_ofRegularIso _ φ, ?_⟩
  let := FusionCategory.simpleUnit (C := C) k
  let := FusionCategory.simpleUnit (C := E) k
  apply comul_mul_isIso_of_dimensionEnd_ne_zero k (A) φ (connected_internalEnd k (fusionWitness (C := E) k (𝟙_ C) (𝟙_ C)))
  rw [fusion_dimensionEnd k T orbit (FusionCenter.simpleDoubleDualIso k)]
  exact smul_ne_zero (FusionCenter.categoricalDimOfIso_ne_zero k _) (id_nonzero _)

end CatLib.CanonicalAlgebra
