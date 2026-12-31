/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:29:23 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ColoredBraidSplitting
public import CatLib.FusionCategory.Frobenius.BraidedSpectrum

/-! # Arithmetic of braid spectra under semilinear extension

Compare traces of every power in bases over the common form.
The action on a reducible output is tested one simple summand at a time.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 870000

open Semisimple Module
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

variable {K k I : Type*} [Field K] [Field k] [IsAlgClosed K] [IsAlgClosed k]
  {B C : Type*} [Category* B] [Category* C] [BraidedFusionCategory K B] [BraidedFusionCategory k C]
  (a : BraidedBaseChange K k B C)

open ArtinBraid BraidPadding Limits

omit [IsAlgClosed k] in
theorem braid_trace (X : B) {U : C} (x : U ≅ a.F.obj X) (i : SimpleClass B)
    {T : C} (u : T ≅ a.F.obj i.rep) {n : ℕ} (g : GroupOn n) :
    LinearMap.trace k _ (braidMultiplicityAction k U T n g) =
      a.field (LinearMap.trace K _ (braidMultiplicityAction K X i.rep n g)) := by
  let b := finBasis K (i.rep ⟶ word X n)
  obtain ⟨c,e⟩ := braid_entries a x n i u b
  change LinearMap.trace k _ (actionOn k U T n g) =
    a.field (LinearMap.trace K _ (actionOn K X i.rep n g))
  rw [LinearMap.trace_eq_matrix_trace k c,LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace,Matrix.diag_apply,e,map_sum]

variable [CharZero k]

theorem spectrum (spec : Palcoux.Proposition41) : MonochromaticBraidSpectrum k C := by
  rw [monochromaticBraidSpectrum_iff_characters]
  intro X S _ n g
  obtain ⟨D,_,_,⟨m⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  let L := m.left
  let R := m.right
  let A := L.F.objPreimage X
  let P := L.F.objPreimage S
  have xp : Simple (L.F.obj P) := Simple.of_iso (L.F.objObjPreimageIso S)
  have sp : Simple P := (simple_iff L P).mpr xp
  let i := SimpleClass.of P
  let s : S ≅ L.F.obj i.rep :=
    (L.F.objObjPreimageIso S).symm ≪≫ L.F.mapIso (SimpleClass.repOfIso P).symm
  have sr := (simple_iff R i.rep).mp inferInstance
  have h := (monochromaticBraidSpectrum_iff_characters ℂ).mp
    (braided_spectrum_of_proposition41 spec D) (R.F.obj A) (R.F.obj i.rep) n g
  rw [braid_trace R A (Iso.refl _) i (Iso.refl _) g] at h
  rw [braid_trace L A (L.F.objObjPreimageIso X).symm i s g]
  exact ((isIntegral_algHom_iff R.field.toIntAlgHom R.field.injective).mp h).map L.field.toIntAlgHom

theorem all_spectra (spec : Palcoux.Proposition41) (X S : C) {n : ℕ} (g : GroupOn n)
    (z : k) (hz : (braidMultiplicityAction k X S n g).HasEigenvalue z) :
    IsIntegral ℤ z := by
  obtain ⟨u,hu,hn⟩ := hz.exists_hasEigenvector
  have he : u ≫ move X g = z • u := Module.End.mem_eigenspace_iff.mp hu
  obtain ⟨m,P,_,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) S
  obtain ⟨i,hi⟩ : ∃ i, (biproduct.ι P i ≫ e.inv) ≫ u ≠ 0 := by
    by_contra! zero
    apply hn
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    rw [Limits.comp_zero,Limits.comp_zero,← Category.assoc,zero]
  apply spectrum spec X (P i) n g z
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (biproduct.ι P i ≫ e.inv) ≫ u)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hi⟩
  change (_ ≫ u) ≫ move X g = _
  rw [Category.assoc,he,Linear.comp_smul]

open ColoredBraid in
theorem mixed_spectra (spec : Palcoux.Proposition41) {n : ℕ} (w : Fin n → I) (A : I → C)
    [HasBiproduct A] (S : C) (g : stabilizer w) (z : k)
    (hz : (multiplicityAction w k A S g).HasEigenvalue z) : IsIntegral ℤ z :=
  all_spectra spec (⨁ A) S g.val z (eigenvalue_ambient w k A S g hz)

end CatLib.Frobenius.Fields
