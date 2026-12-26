/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.FusionCategory.ModularExtension.ChargedTruncation.Component
public import CatLib.TensorCategory.CentralizerFunctor

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# The charged truncation of the Drinfeld centre

* `CatLib.FusionCategory.ModularExtension.exists_isCharged_drinfeldCenter`: a self-dual simple object of the Drinfeld centre
  of a braided fusion category with double braiding `-1` with the transparent fermion gives a
  charged truncation of the centre whose first part is the image of the category.
-/

universe v u

namespace CatLib.FusionCategory.ModularExtension

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [AdmitsFusion ℂ C]
  [AdmitsFusion ℂ (Center C)] [RightRigidCategory (Center C)]

/-- A self-dual simple object of the Drinfeld centre of `C` with double braiding `-1` with the
image of the transparent fermion gives a truncation of the centre, charged for this image, whose
first part is the essential image of `C`. -/
theorem exists_isCharged_drinfeldCenter {f : C} (hf : mugerCenter C f) [Simple f]
    (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hf' : ∀ c : C, mugerCenter C c → Simple c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ f))
    {w : Center C} [Simple w]
    (hw : (β_ ((Center.ofBraided C).obj f) w).hom ≫
        (β_ w ((Center.ofBraided C).obj f)).hom =
      -𝟙 ((Center.ofBraided C).obj f ⊗ w))
    (hdual : Nonempty ((wᘁ : Center C) ≅ w)) :
    ∃ T : Truncation (Center C), T.IsCharged ((Center.ofBraided C).obj f) ∧
      ∀ a, T.inD a ↔ (Center.ofBraided C).essImage a := by
  let F := Center.ofBraided C
  have : F.Full := Center.full_ofBraided
  have : F.Faithful := Center.faithful_ofBraided
  have : F.Additive := Center.additive_ofBraided
  have : F.Linear ℂ := Center.linear_ofBraided ℂ
  let _ := AdmitsLocallyFinite.toAbelian ℂ C
  let _ := AdmitsLocallyFinite.toAbelian ℂ (Center C)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := Center C)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := Center C)
  have hP : IsThickMonoidal F.essImage := isThickMonoidal_essImage F
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := (Center C))
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  have hsimple : ∀ V : C, Simple (F.obj V) ↔ Simple V := fun V => by
    have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := ℂ) X Y
    have := fun X Y : Center C => AdmitsLocallyFinite.finite_hom (k := ℂ) X Y
    have h := (LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := V) (Y := V))
      ⟨F.map_injective, F.map_surjective⟩).finrank_eq
    exact ⟨fun _ => CatLib.TensorCategory.simple_of_finrank_end_eq_one ℂ V
        (h.trans (finrank_endomorphism_simple_eq_one ℂ (F.obj V))),
      fun _ => CatLib.TensorCategory.simple_of_finrank_end_eq_one ℂ (F.obj V)
        (h.symm.trans (finrank_endomorphism_simple_eq_one ℂ V))⟩
  have : Simple (F.obj f) := (hsimple f).2 inferInstance
  obtain ⟨t⟩ := hff
  refine exists_isCharged F.essImage (F.obj_mem_essImage f) ?_
    ⟨Functor.Monoidal.μIso F f f ≪≫ F.mapIso t ≪≫ (Functor.Monoidal.εIso F).symm⟩ ?_ ?_ hw hdual
  · exact (Center.forget _).map_injective
      (hβ.trans (by rw [Functor.map_neg, CategoryTheory.Functor.map_id]; rfl))
  · rintro c hc ⟨V, ⟨e⟩⟩ hcent
    have hV : mugerCenter C V := mugerCenter_iff.2 fun W => Centralizes.of_map F
      ((hcent _ (F.obj_mem_essImage W)).of_iso_left e.symm)
    have : Simple V := (hsimple V).1 (Simple.of_iso e)
    rcases hf' V hV inferInstance with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact Or.inl ⟨e.symm ≪≫ F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm⟩
    · exact Or.inr ⟨e.symm ≪≫ F.mapIso i⟩
  · rintro _ ⟨W, ⟨e⟩⟩
    exact (Centralizes.map F (mugerCenter_iff.1 hf W)).of_iso_right e

end CatLib.FusionCategory.ModularExtension
