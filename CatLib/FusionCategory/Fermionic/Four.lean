/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:19:02 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Split

/-! # The dimension-four witness for a split sector -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {B : SuperWitt.Model k} {X Y : Witt.Model k}

variable (i : LinearBraidedEmbedding k B.C X.C)

/-- A modular subcategory of dimension four containing the distinguished fermion. -/
def Four : Prop :=
  ∃ E : Witt.Model k, ∃ j : LinearBraidedEmbedding k E.C X.C,
    fusionGlobalFPDim (C := E.C) k = 4 ∧
    j.F.essImage (i.F.obj (B.base.F.obj (SVec.oddLine k)))

/-- Testing the centralizer on the odd line suffices. -/
theorem centralizes_sVec (j : LinearBraidedEmbedding k (SVec k) X.C) (W : X.C)
    (h : Centralizes (j.F.obj (SVec.oddLine k)) W) (V : SVec k) :
    Centralizes (j.F.obj V) W := by
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k V
  apply Centralizes.symm
  apply Centralizes.of_mono_right _ (j.F.mapIso e ≪≫ j.F.mapBiproduct (fun a => (v a).rep)).hom
  apply Centralizes.biproduct_right
  intro a
  rcases SVec.simple_iso_unit_or_odd k (v a).rep with s | s
  · exact (Centralizes.unit_left W).symm.of_mono_right
      (j.F.mapIso s.some ≪≫ (Functor.Monoidal.εIso j.F).symm).hom
  · exact h.symm.of_mono_right (j.F.mapIso s.some).hom

/-- Restrict a subcategory of the ambient category to the given sector. -/
theorem restrict {D : Witt.Model k} (j : LinearBraidedEmbedding k D.C X.C)
    (h : ∀ V, i.F.essImage (j.F.obj V)) : Nonempty (LinearBraidedEmbedding k D.C B.C) := by
  let := SimpleClass.fintype k X.C
  let S := FusionImage.classes k i.F i.ff
  let a := i.restrict S.property (fun V =>
    (FusionImage.property k i.F i.ff _).mpr (i.F.obj_mem_essImage V))
  let b := j.restrict S.property (fun V => (FusionImage.property k i.F i.ff _).mpr (h V))
  let := a.ff.full
  let := a.ff.faithful
  let : a.F.EssSurj := ⟨fun W => by
    apply (i.restrict_essImage _ _ W).mpr
    exact (FusionImage.property k i.F i.ff _).mp W.property⟩
  let : a.F.IsEquivalence := {}
  let e : LinearBraidedEquivalence k B.C S.Category := {
    equiv := a.F.asEquivalence
    braided := inferInstanceAs a.F.Braided
    additive := inferInstanceAs a.F.Additive
    linear := inferInstanceAs (a.F.Linear k) }
  exact ⟨b.trans { F := e.symm.equiv.functor, ff := e.symm.equiv.fullyFaithfulFunctor }⟩

theorem half_iff_four (h : SuperWitt.IsMinimalExtension B X i) : Half B ↔ Four i := by
  have dim := (SuperWitt.isMinimalExtension_iff i).mp h
  constructor
  · rintro ⟨D,⟨j⟩,d⟩
    obtain ⟨E,a,test,p⟩ := complement (X := X) (Y := D) (j.trans i)
    refine ⟨E,a,?_,(test _).mpr fun V => (i.centralizes _ _).mpr
      (((B.base.transparent _).mp (B.base.F.obj_mem_essImage _) (j.F.obj V)).symm)⟩
    apply mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k D.C)))
    rw [p,← dim,← d]
    ring
  rintro ⟨E,j,d,⟨U,⟨e⟩⟩⟩
  obtain ⟨D,a,test,p⟩ := complement (X := X) (Y := E) j
  have mem (V : D.C) : i.F.essImage (a.F.obj V) := by
    apply ((B.base.minimal_iff i).mp h _).mpr
    exact centralizes_sVec (B.base.toLinearBraidedEmbedding.trans i) _
      ((((test _).mp (a.F.obj_mem_essImage V) U).symm.of_mono_right e.inv).symm)
  refine ⟨D,restrict i a mem,?_⟩
  rw [d,← dim] at p
  linarith

/-- Bruillard et al., Theorem 3.1. -/
theorem split_criterion (h : SuperWitt.IsMinimalExtension B X i) :
    List.TFAE [Split B, Half B, Four i] := by
  tfae_have 1 ↔ 2 := split_iff_half
  tfae_have 2 ↔ 3 := half_iff_four i h
  tfae_finish

end CatLib.Fermionic
