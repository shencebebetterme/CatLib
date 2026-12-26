/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The data of a pre-modular category under braided equivalences that preserve the twists.
-/
public import CatLib.TensorCategory.Equivalence.Simples.Properties
public import CatLib.TensorCategory.GaussSum.Laws
public import CatLib.TensorCategory.RibbonEquivalence

@[expose] public section
open CatLib
/-! # Modular data under equivalences that preserve the twists -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v v₁ v₂ u₁ u₂ u₃

section Data

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- Under a linear braided equivalence that preserves the twists, the S-matrix entry of the
classes `[F X]`, `[F Y]` is the S-matrix entry of `[X]`, `[Y]`. -/
theorem sMatrix_map (h : PreservesTwist F θ θ') (a b : SimpleClass C) :
    sMatrix k θ' (SimpleClass.mapEquivalence F a) (SimpleClass.mapEquivalence F b) = sMatrix k θ a b := by
  let ea := SimpleClass.mapRepIso F a
  let eb := SimpleClass.mapRepIso F b
  unfold sMatrix
  rw [sPairing_congr θ' ea eb, endScalar_sPairing_map k F h]

/-- Under a linear braided equivalence that preserves the twists, the S-matrix of the
target is the S-matrix of the source, reindexed along the bijection of simple classes. -/
theorem sMatrix_reindex (h : PreservesTwist F θ θ') :
    Matrix.reindex (SimpleClass.equivOfEquivalence F.asEquivalence)
      (SimpleClass.equivOfEquivalence F.asEquivalence) (sMatrix k θ) = sMatrix k θ' := by
  ext a b
  obtain ⟨a, rfl⟩ := (SimpleClass.equivOfEquivalence F.asEquivalence).surjective a
  obtain ⟨b, rfl⟩ := (SimpleClass.equivOfEquivalence F.asEquivalence).surjective b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact (sMatrix_map k F h a b).symm

/-- Under a linear braided equivalence that preserves the twists, `θ` is a pre-modular
structure if and only if `θ'` is. -/
theorem isPremodular_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsPremodular k θ ↔ IsPremodular k θ' := by
  have hT : IsTensorEquivalent k C D :=
    ⟨F, inferInstance, IsFaithfulExactLinear.of_isEquivalence F, inferInstance⟩
  unfold IsPremodular
  rw [hT.isFusion_iff, isRibbon_iff_of_preservesTwist F h]

/-- Under a linear braided equivalence that preserves the twists, the S-matrices of the two
categories are non-degenerate together. -/
theorem nondegenerate_sMatrix_iff_of_preservesTwist [Finite (SimpleClass C)]
    [Finite (SimpleClass D)] (h : PreservesTwist F θ θ') :
    (sMatrix k θ).Nondegenerate ↔ (sMatrix k θ').Nondegenerate := by
  classical
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_iff_det_ne_zero,
    ← sMatrix_reindex k F h, Matrix.det_reindex_self]

/-- Under a linear braided equivalence that preserves the twists, `θ` is a modular
structure if and only if `θ'` is. -/
theorem isModular_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsModular k θ ↔ IsModular k θ' := by
  unfold IsModular
  rw [isPremodular_iff_of_preservesTwist k F h]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass D) :=
      Finite.of_equiv _ (SimpleClass.equivOfEquivalence F.asEquivalence)
    exact ⟨hfin', (nondegenerate_sMatrix_iff_of_preservesTwist k F h).1 hnd⟩
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass C) :=
      Finite.of_equiv _ (SimpleClass.equivOfEquivalence F.asEquivalence).symm
    exact ⟨hfin', (nondegenerate_sMatrix_iff_of_preservesTwist k F h).2 hnd⟩

end Data

section Complex

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

end Complex

section Relation

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

namespace IsRibbonEquivalent

end IsRibbonEquivalent

end Relation

section Trans

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θ'' : 𝟭 E ≅ 𝟭 E}

end Trans

end CatLib.TensorCategory
