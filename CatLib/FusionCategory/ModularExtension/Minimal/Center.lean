/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.TensorCategory.Center.Fusion
public import CatLib.TensorCategory.Center.Factorization.Properties
public import CatLib.TensorCategory.Center.FusionPivotal

/-! # The center as a minimal extension of a symmetric category -/

@[expose] public section
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory

variable (E : Type*) [Category* E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]

/-- The canonical embedding of a symmetric fusion category into its Drinfeld
center is a minimal nondegenerate extension. -/
theorem isMinimalExtension_ofBraided [MonoidalPreadditive E] [MonoidalLinear ℂ E] :
    IsMinimalExtension (Center.ofBraided E) := by
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := E)
  refine ⟨Center.isFusion_of_isFusion_of_charZero ℂ,
    Center.hasTrivialMugerCenter_of_isFusion ℂ inferInstance,
    Center.additive_ofBraided, Center.linear_ofBraided ℂ,
    Center.full_ofBraided, Center.faithful_ofBraided, ?_⟩
  have hmap : (mugerCenter E).map (Center.ofBraided E) = (Center.ofBraided E).essImage := by
    ext Y
    exact ⟨fun ⟨X, _, e⟩ => ⟨X, e⟩,
      fun ⟨X, e⟩ => ⟨X, mugerCenter_iff.mpr (SymmetricCategory.symmetry X), e⟩⟩
  rw [hmap, Center.centralizer_essImage_ofBraided]
  have e (X : E) : (FusionCenter.reverseBraided (A := E)).obj X ≅ (Center.ofBraided E).obj X := by
    refine @Center.isoMk _ _ _ _ _ ⟨𝟙 X, fun U => ?_⟩ (inferInstance : IsIso (𝟙 X))
    change 𝟙 X ▷ U ≫ (β_ X U).hom = (β_ U X).inv ≫ U ◁ 𝟙 X
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      SymmetricCategory.braiding_swap_eq_inv_braiding]
  ext Y
  exact ⟨fun ⟨X, ⟨i⟩⟩ => ⟨X, ⟨(e X).symm ≪≫ i⟩⟩,
    fun ⟨X, ⟨i⟩⟩ => ⟨X, ⟨e X ≪≫ i⟩⟩⟩

end CatLib.TensorCategory
