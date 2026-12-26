/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The data of a pre-modular category under braided equivalences that preserve the twists.
-/
public import Canon.Lemmas.TensorCat.Equivalence.Simples.Additional
public import Canon.Lemmas.TensorCat.GaussSum
public import Canon.TensorCat.RibbonEquivalence

@[expose] public section
/-! # Modular data under equivalences that preserve the twists -/

namespace TensorCat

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

/-- Under a linear braided equivalence that preserves the twists, the twist scalar of the
representative of the class `[F X]` is that of the representative of `[X]`. -/
theorem twistScalar_out_map (h : PreservesTwist F θ θ') (a : SimpleClass C) :
    twistScalar k θ' (SimpleClass.map F a).out = twistScalar k θ a.out := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  rw [twistScalar_eq_of_iso k θ' e, twistScalar_map k F h]

/-- Under a linear braided equivalence that preserves the twists, the dimension of the
representative of the class `[F X]` is that of the representative of `[X]`. -/
theorem ribbonScalarDim_out_map (h : PreservesTwist F θ θ') (a : SimpleClass C) :
    ribbonScalarDim k θ' (SimpleClass.map F a).out = ribbonScalarDim k θ a.out := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  rw [ribbonScalarDim_eq_of_iso k θ' e, ribbonScalarDim_map k F h]

/-- Under a linear braided equivalence that preserves the twists, the S-matrix entry of the
classes `[F X]`, `[F Y]` is the S-matrix entry of `[X]`, `[Y]`. -/
theorem sMatrix_map (h : PreservesTwist F θ θ') (a b : SimpleClass C) :
    sMatrix k θ' (SimpleClass.map F a) (SimpleClass.map F b) = sMatrix k θ a b := by
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_map_iso F a
  obtain ⟨eb⟩ := SimpleClass.nonempty_out_map_iso F b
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

/-- Under a linear braided equivalence that preserves the twists, a sum over the simple
classes of an expression in the twist and the dimension of a class is the same in both
categories. -/
theorem finsum_twistScalar_ribbonScalarDim_map {M : Type*} [AddCommMonoid M]
    (h : PreservesTwist F θ θ') (G : k → k → M) :
    ∑ᶠ a : SimpleClass D, G (twistScalar k θ' a.out) (ribbonScalarDim k θ' a.out) =
      ∑ᶠ a : SimpleClass C, G (twistScalar k θ a.out) (ribbonScalarDim k θ a.out) := by
  rw [← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  rw [SimpleClass.equivOfEquivalence_apply]
  exact congrArg₂ G (twistScalar_out_map k F h a) (ribbonScalarDim_out_map k F h a)

/-- Under a linear braided equivalence that preserves the twists, `θ` is a pre-modular
structure if and only if `θ'` is. -/
theorem isPremodular_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsPremodular k θ ↔ IsPremodular k θ' := by
  have hT : IsTensorEquivalent k C D :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  unfold IsPremodular
  rw [hT.isFusion_iff, isRibbon_iff_of_preservesTwist F h]

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same dimension `∑ dim(X)^2`. -/
theorem premodularDim_map (h : PreservesTwist F θ θ') :
    premodularDim k θ' = premodularDim k θ := by
  have hA : premodularDimAux k θ' = premodularDimAux k θ :=
    finsum_twistScalar_ribbonScalarDim_map k F h fun _ d => d ^ 2
  by_cases hθ : IsPremodular k θ
  · rw [premodularDim, premodularDim, ite_eq_left hθ,
      ite_eq_left ((isPremodular_iff_of_preservesTwist k F h).1 hθ), hA]
  · rw [premodularDim, premodularDim, ite_eq_right hθ,
      ite_eq_right fun h' => hθ ((isPremodular_iff_of_preservesTwist k F h).2 h')]

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same Gauss sums. -/
theorem gaussSum_map (h : PreservesTwist F θ θ') (ε : ℤˣ) :
    gaussSum k θ' ε = gaussSum k θ ε := by
  have hA : gaussSumAux k θ' ε = gaussSumAux k θ ε :=
    finsum_twistScalar_ribbonScalarDim_map k F h fun t d => t ^ (ε : ℤ) * d ^ 2
  by_cases hθ : IsPremodular k θ
  · rw [gaussSum, gaussSum, ite_eq_left hθ,
      ite_eq_left ((isPremodular_iff_of_preservesTwist k F h).1 hθ), hA]
  · rw [gaussSum, gaussSum, ite_eq_right hθ,
      ite_eq_right fun h' => hθ ((isPremodular_iff_of_preservesTwist k F h).2 h')]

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

/-- Under a linear braided equivalence that preserves the twists, `θ` is positive if and
only if `θ'` is. -/
theorem isPositiveTwist_map_iff (h : PreservesTwist F θ θ') :
    IsPositiveTwist (RingHom.id ℂ) θ ↔ IsPositiveTwist (RingHom.id ℂ) θ' := by
  unfold IsPositiveTwist
  rw [isPremodular_iff_of_preservesTwist ℂ F h]
  refine and_congr_right fun _ => ⟨fun hθ b => ?_, fun hθ' a => ?_⟩
  · obtain ⟨a, rfl⟩ := (SimpleClass.map_bijective F).2 b
    rw [ribbonScalarDim_out_map ℂ F h]
    exact hθ a
  · rw [← ribbonScalarDim_out_map ℂ F h]
    exact hθ' (SimpleClass.map F a)

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same multiplicative central charge. -/
theorem centralCharge_map (h : PreservesTwist F θ θ') :
    centralCharge (RingHom.id ℂ) θ' = centralCharge (RingHom.id ℂ) θ := by
  rw [centralCharge_eq, centralCharge_eq, gaussSum_map ℂ F h, premodularDim_map ℂ F h]

end Complex

section Relation

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A braided tensor functor that is an equivalence and carries a ribbon
structure `θ` to an automorphism `θ'` of the identity functor gives a ribbon equivalence: `θ'` is
then a ribbon structure as well. -/
theorem IsRibbonEquivalent.of_preservesTwist (F : C ⥤ D) [F.Braided] (hF : IsTensorFunctor k F)
    [hE : F.IsEquivalence] (hθ : IsRibbon θ) (h : PreservesTwist F θ θ') :
    IsRibbonEquivalent k θ θ' :=
  ⟨hθ, (isRibbon_iff_of_preservesTwist F h).1 hθ, F, inferInstance, hF, hE, h⟩

/-- Ribbon equivalence in terms of equivalences of categories: both automorphisms are ribbon
structures, and some equivalence has a braided monoidal, additive and linear functor that preserves
them. -/
theorem isRibbonEquivalent_iff_exists_equivalence :
    IsRibbonEquivalent k θ θ' ↔
      IsRibbon θ ∧ IsRibbon θ' ∧
        ∃ (e : C ≌ D) (_ : e.functor.Braided), e.functor.Additive ∧ e.functor.Linear k ∧
          PreservesTwist e.functor θ θ' := by
  constructor
  · rintro ⟨h, h', F, hB, hF, hE, hθ⟩
    exact ⟨h, h', F.asEquivalence, hB, hF.additive, hF.linear, hθ⟩
  · rintro ⟨h, h', e, hB, hA, hL, hθ⟩
    exact ⟨h, h', e.functor, hB, IsTensorFunctor.of_isEquivalence e.functor, inferInstance, hθ⟩

namespace IsRibbonEquivalent

/-- Ribbon equivalence is symmetric. -/
theorem symm (h : IsRibbonEquivalent k θ θ') : IsRibbonEquivalent k θ' θ := by
  obtain ⟨ht, ht', e, hB, hA, hL, hθ⟩ := isRibbonEquivalent_iff_exists_equivalence.1 h
  let _ := inverseBraided e
  exact ⟨ht', ht, e.inverse, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse,
    inferInstance, PreservesTwist.inverse e hθ⟩

/-- For ribbon equivalent categories, `θ` is a modular structure if and only if `θ'` is. -/
theorem isModular_iff (h : IsRibbonEquivalent k θ θ') : IsModular k θ ↔ IsModular k θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact isModular_iff_of_preservesTwist k F hθ

/-- Ribbon equivalent categories have the same Gauss sums. -/
theorem gaussSum_eq (h : IsRibbonEquivalent k θ θ') (ε : ℤˣ) :
    gaussSum k θ ε = gaussSum k θ' ε := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact (gaussSum_map k F hθ ε).symm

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

/-- Ribbon equivalence is transitive. -/
theorem IsRibbonEquivalent.trans (h₁ : IsRibbonEquivalent k θ θ')
    (h₂ : IsRibbonEquivalent k θ' θ'') : IsRibbonEquivalent k θ θ'' := by
  obtain ⟨ht, -, F, hB, hF, hE, hθ⟩ := h₁
  obtain ⟨-, ht'', G, hB', hG, hE', hθ'⟩ := h₂
  exact ⟨ht, ht'', F ⋙ G, inferInstance, hF.comp hG, inferInstance,
    PreservesTwist.comp hθ hθ'⟩

end Trans

end TensorCat
