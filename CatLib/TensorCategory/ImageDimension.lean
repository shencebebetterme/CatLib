/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:12:12 +08:00
-/
module

public import CatLib.TensorCategory.FullSubquotients

/-! # Dimension and factorizations of tensor functors (EGNO 6.3.5–6)

The image calculation is invariant under a choice of intermediate category.
It applies to a dominant functor followed by a full tensor functor. The
obstruction to factorization through a smaller category needs neither of
these restrictions on the factors.
-/

@[expose] public section
namespace CatLib

open CategoryTheory FiniteTensorCategory

variable {C E D : Type*} [Category* C] [Category* E] [Category* D]

/-- If the composite is dominant, so is the outer functor. -/
theorem IsDominant.of_comp_iso {F : C ⥤ E} {G : E ⥤ D} {H : C ⥤ D}
    (h : IsDominant H) (e : F ⋙ G ≅ H) : IsDominant G := by
  intro Y
  obtain ⟨X, S, i, p, hi, hp⟩ := h Y
  exact ⟨F.obj X, S, i ≫ e.inv.app X, p, inferInstance, hp⟩

/-- Postcomposition by an equivalence preserves dominance. -/
theorem IsDominant.comp_equivalence_iso {F : C ⥤ E} {G : E ⥤ D} {H : C ⥤ D}
    (h : IsDominant F) [G.IsEquivalence] (e : F ⋙ G ≅ H) : IsDominant H := by
  intro Y
  obtain ⟨X, S, i, p, hi, hp⟩ := h (G.objPreimage Y)
  exact ⟨X, G.obj S, G.map i ≫ e.hom.app X, G.map p ≫ (G.objObjPreimageIso Y).hom,
    inferInstance, inferInstance⟩

namespace IsTensorFunctor

section
variable (k : Type*) [Field k] [IsAlgClosed k] [FiniteTensorCategory k E] [TensorCategory k D]
    (F : C ⥤ E) (G : E ⥤ D) [G.Additive] [G.Monoidal] [IsTensorFunctor k G] {H : C ⥤ D}

include k in
/-- A full tensor embedding realizes the subquotient image precisely when
the factor through it is dominant. The proof uses preservation of simples to
lift subobjects back through the embedding. -/
theorem dominant_iff_image [G.Full] (e : F ⋙ G ≅ H) :
    IsDominant F ↔ subquotientImage H = G.essImage := by
  constructor
  · intro dom
    funext Y
    apply propext
    constructor
    · rintro ⟨X, S, i, p, hi, hp⟩
      exact (subquotientImage_iff k G Y).mp
        ⟨F.obj X, S, i ≫ e.inv.app X, p, inferInstance, hp⟩
    · rintro ⟨X, ⟨j⟩⟩
      obtain ⟨Z, S, i, p, hi, hp⟩ := dom X
      have ex := (toQuasiTensorStructure k G).exactSeq
      have := G.preservesMonomorphisms_of_preserves_shortExact_left
        (fun s h => ⟨(ex s h).exact, (ex s h).mono_f⟩)
      have := G.preservesEpimorphisms_of_preserves_shortExact_right
        (fun s h => ⟨(ex s h).exact, (ex s h).epi_g⟩)
      exact ⟨Z, G.obj S, G.map i ≫ e.hom.app Z, G.map p ≫ j.hom,
        inferInstance, inferInstance⟩
  · intro image X
    have mem : subquotientImage H (G.obj X) := by
      rw [image]
      exact ⟨X, ⟨Iso.refl _⟩⟩
    obtain ⟨Z, S, i, p, hi, hp⟩ := mem
    obtain ⟨W, ⟨j⟩⟩ := essImage_of_mono k G (X := F.obj Z) (i ≫ e.inv.app Z)
    refine ⟨Z, W, G.preimage (j.hom ≫ i ≫ e.inv.app Z), G.preimage (j.hom ≫ p),
      G.mono_of_mono_map ?_, G.epi_of_epi_map ?_⟩ <;> rw [G.map_preimage] <;> infer_instance

end

variable (k : Type*) [Field k] [IsAlgClosed k] [FiniteTensorCategory k C]
    [FiniteTensorCategory k E] [FiniteTensorCategory k D]
    (F : C ⥤ E) (G : E ⥤ D) [F.Additive] [F.Monoidal] [G.Additive] [G.Monoidal]
    [IsTensorFunctor k F] [IsTensorFunctor k G] {H : C ⥤ D}

/-- EGNO 6.3.5 for a dominant–full factorization. Both equalities refer to
the dimension of the same intermediate category, independently of its model. -/
theorem imageDimension [G.Full] (dom : IsDominant F) (e : F ⋙ G ≅ H) :
    (globalFPDim k E = globalFPDim k C ↔ H.Full) ∧
    (globalFPDim k E = globalFPDim k D ↔ IsDominant H) := by
  have src := surjectiveDimension k F dom
  have tgt := injectiveDimension k G
  constructor
  · constructor
    · intro eq
      have := src.2.mp eq.symm
      exact Functor.Full.of_iso e
    · intro full
      have := Functor.Full.of_comp_faithful_iso e
      exact le_antisymm src.1 (injectiveDimension k F).1
  · constructor
    · intro eq
      have := tgt.2.mp eq
      exact dom.comp_equivalence_iso e
    · intro h
      exact le_antisymm tgt.1 (surjectiveDimension k G (h.of_comp_iso e)).1

/-- EGNO 6.3.5 in terms of the book's image. Here `G` presents the full
subcategory of subquotients, and `F` is the corresponding corestriction. -/
theorem subquotientImageDimension [G.Full] (e : F ⋙ G ≅ H)
    (image : subquotientImage H = G.essImage) :
    (globalFPDim k E = globalFPDim k C ↔ H.Full) ∧
    (globalFPDim k E = globalFPDim k D ↔ IsDominant H) :=
  imageDimension k F G ((dominant_iff_image k F G e).mpr image) e

/-- EGNO 6.3.6. A factorization through a category of strictly smaller
dimension than either endpoint rules out both injectivity and surjectivity. -/
theorem not_full_not_dominant (e : F ⋙ G ≅ H)
    (lt : globalFPDim k E < min (globalFPDim k C) (globalFPDim k D)) :
    ¬ H.Full ∧ ¬ IsDominant H := by
  obtain ⟨ltC, ltD⟩ := lt_min_iff.mp lt
  constructor
  · intro full
    have := Functor.Full.of_comp_faithful_iso e
    exact ltC.not_ge (injectiveDimension k F).1
  · intro dom
    exact ltD.not_ge (surjectiveDimension k G (dom.of_comp_iso e)).1

end IsTensorFunctor
end CatLib
