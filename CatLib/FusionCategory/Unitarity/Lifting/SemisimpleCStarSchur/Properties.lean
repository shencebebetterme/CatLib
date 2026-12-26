/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Unitarise.SemisimpleCStarSchur.
-/
module
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion.Properties
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarSchur

@[expose] public section
open CatLib
/-! # Semisimple C*-categories by objects with scalar endomorphisms -/

universe v u

open CategoryTheory CategoryTheory.Limits Filter Topology

namespace CatLib.TensorCategory

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D] [DaggerLinear D]

/-- With a proper dagger, a non-zero morphism between objects with scalar endomorphisms is an
isomorphism. -/
theorem isIso_of_ne_zero_of_scalar_end
    (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0) {S T : D}
    (hS : Function.Bijective (algebraMap ℂ (End S)))
    (hT : Function.Bijective (algebraMap ℂ (End T))) (f : S ⟶ T) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq hS (f ≫ dagger f)
  obtain ⟨e, he⟩ := exists_smul_id_eq hT (dagger f ≫ f)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have := hproper (dagger f) (by rw [dagger_dagger]; exact hc.symm)
    exact hf (by rw [← dagger_dagger f, this, dagger_zero])
  have h : c • f = e • f := by
    calc c • f = (c • 𝟙 S) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
      _ = f ≫ (e • 𝟙 T) := by rw [hc, he, Category.assoc]
      _ = e • f := by rw [Linear.comp_smul, Category.comp_id]
  have hce : c = e := by
    by_contra hne
    have h' : (c - e) • f = 0 := by rw [sub_smul, h, sub_self]
    apply hf
    rw [← one_smul ℂ f, ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h', smul_zero]
  refine ⟨⟨c⁻¹ • dagger f, ?_, ?_⟩⟩
  · rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [Linear.smul_comp, ← he, ← hce, smul_smul, inv_mul_cancel₀ hc0, one_smul]

variable (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
  (hdec : ∀ X : D, ∃ (n : ℕ) (S : Fin n → D) (b : Bicone S),
    (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt))

include hproper hdec

/-- With a proper dagger, a category with finite biproducts whose objects are finite biproducts
of objects with scalar endomorphisms is locally finite abelian. -/
theorem isLocallyFinite_of_scalar_biproducts [HasFiniteBiproducts D] : AdmitsLocallyFinite ℂ D :=
  SemisimpleAbelian.isLocallyFinite_of_schur ℂ
    (fun S : D => Function.Bijective (algebraMap ℂ (End S)))
    (fun hS hT f hf => isIso_of_ne_zero_of_scalar_end hproper hS hT f hf)
    (fun S T hS hT => by
      by_cases h : ∀ f : S ⟶ T, f = 0
      · exact ⟨⟨∅, eq_top_iff.2 fun f _ => by simp [h f]⟩⟩
      · obtain ⟨f, hf⟩ := not_forall.1 h
        have := isIso_of_ne_zero_of_scalar_end hproper hS hT f hf
        refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ (S ⟶ T) f) fun g => ?_
        obtain ⟨c, hc⟩ := exists_smul_id_eq hS (g ≫ inv f)
        refine ⟨c, ?_⟩
        rw [LinearMap.toSpanSingleton_apply]
        have h1 := congrArg (fun x => x ≫ f) hc
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Linear.smul_comp,
          Category.id_comp] at h1
        exact h1)
    hdec

/-- With a proper dagger, a category whose objects are finite biproducts of objects with scalar
endomorphisms is semisimple. -/
theorem isSemisimple_of_scalar_biproducts : HasSimpleBiproducts D :=
  SemisimpleAbelian.isSemisimple_of_schur D
    (fun S : D => Function.Bijective (algebraMap ℂ (End S)))
    (fun hS hT f hf => isIso_of_ne_zero_of_scalar_end hproper hS hT f hf) hdec

omit hproper hdec

end CatLib.TensorCategory
