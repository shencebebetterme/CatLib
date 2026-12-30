/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:26:13 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryTransport
public import CatLib.Models.GradedHilbert.BraidedTransport

/-! # Hilbert lifts of marked minimal extensions

A unitary presentation of a marked extension exists exactly when its
target has a Hilbert model. The replacement lives in the universes of
the base and comes with a monoidal comparison of the given markings.
The forgetful map therefore identifies the unitary quotient with the
subset of classes having unitarizable targets, over any braided base.
-/

@[expose] public section
noncomputable section

namespace CatLib.TensorCategory
open CategoryTheory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

universe u v
variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]

theorem ModularExtension.unitaryModel (U : ModularExtension B) :
    Nonempty (UnitaryModel U.carrier) := by
  let := U.isFusion
  let := U.daggerCategory
  let := U.daggerLinear
  let := U.isUnitaryModular
  exact IsUnitaryFusion.unitaryModel U.carrier

/-- Every unitary representative has a positive ribbon structure. -/
theorem Mext.pseudoUnitary (A : ModularExtension B) :
    IsPseudoUnitary A.toMinimal.X.C := by
  have h : Nonempty (GradedHilbert.UnitaryModel A.toMinimal.X.C) := A.unitaryModel
  exact h.some.pseudoUnitary

omit [Preadditive B] [Linear ℂ B] in
/-- An equivalence over a common base preserves the existence of
a Hilbert presentation of the target. -/
theorem _root_.CatLib.LinearBraidedEquivalence.Over.unitaryModel_iff
    {M N : Type*} [Category* M] [Category* N] [Preadditive M] [Preadditive N]
    [Linear ℂ M] [Linear ℂ N] [MonoidalCategory M] [MonoidalCategory N]
    [BraidedCategory M] [BraidedCategory N] {i : B ⥤ M} [i.Braided] {j : B ⥤ N} [j.Braided]
    (h : LinearBraidedEquivalence.Over ℂ i j) :
    Nonempty (UnitaryModel M) ↔ Nonempty (UnitaryModel N) := by
  obtain ⟨e,_⟩ := h
  exact ((isBraidedEquivalent_iff_nonempty ℂ M N).mpr ⟨e⟩).isTensorEquivalent.unitaryModel_iff

/-- Unitarize the given marking up to a braided equivalence over the base.
No compatibility with a chosen dagger on the base is required. -/
theorem IsMinimalExtension.exists_modularExtension_iff
    {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] {i : B ⥤ M} [i.Braided]
    (h : IsMinimalExtension i) :
    (∃ U : ModularExtension B, LinearBraidedEquivalence.Over ℂ i U.ι) ↔
      Nonempty (UnitaryModel M) := by
  constructor
  · rintro ⟨U,e⟩
    exact e.unitaryModel_iff.mpr U.unitaryModel
  · rintro ⟨V⟩
    let := h.isFusion
    let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := M)).some
    let := AdmitsFusion.withDuals ℂ M
    let := V.braidedFusion
    let := AdmitsFusion.ofExisting ℂ V.Category
    let := IsUnitaryFusion.ofExisting V.Category
    obtain ⟨P,_,_,_,_,⟨e⟩⟩ := IsUnitaryBraidedFusion.exists_model.{u,v} (D := V.Category)
    let t := V.braidedComparison.symm.trans e
    let F := t.equiv.functor
    let : F.Linear ℂ := t.linear
    exact ⟨.ofUnitary _ (h.comp_equivalence F), LinearBraidedEquivalence.Over.comp_equivalence i F⟩

namespace MinimalMext

/-- A class of marked extensions whose ambient fusion category can
be presented on graded Hilbert spaces. -/
def IsUnitarizable : MinimalMext B → Prop :=
  Quotient.lift (fun E => Nonempty (UnitaryModel E.carrier)) (by
    intro E F h
    exact propext (LinearBraidedEquivalence.Over.unitaryModel_iff
      (show LinearBraidedEquivalence.Over ℂ E.ι F.ι from h)))

@[simp] theorem isUnitarizable_cls (E : MinimalExtension B) :
    IsUnitarizable E.cls ↔ Nonempty (UnitaryModel E.carrier) := Iff.rfl

@[simp] theorem isUnitarizable_precomp
    {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] (e : LinearBraidedEquivalence ℂ D B) (x : MinimalMext B) :
    IsUnitarizable (precomp e x) ↔ IsUnitarizable x := by
  induction x using Quotient.ind with
  | _ E =>
    obtain ⟨F,h⟩ := E.exists_precomp e
    change IsUnitarizable (precomp e E.cls) ↔ IsUnitarizable E.cls
    rw [(precomp_apply_eq_iff e E F).mpr h]
    exact h.unitaryModel_iff.symm

end MinimalMext

namespace Mext

/-- The exact obstruction to lifting an individual algebraic extension
class. The lifted class is automatically unique. -/
theorem existsUnique_iff (y : MinimalMext B) :
    (∃! x : Mext B, forget x = y) ↔ y.IsUnitarizable := by
  obtain ⟨E,rfl⟩ := Quotient.exists_rep y
  change (∃! x : Mext B, forget x = E.cls) ↔ Nonempty (UnitaryModel E.carrier)
  rw [← E.isMinimalExtension.exists_modularExtension_iff]
  constructor
  · rintro ⟨x,h,_⟩
    obtain ⟨U,rfl⟩ := Quotient.exists_rep x
    exact ⟨U,((forget_eq_iff U E).mp h).symm⟩
  · rintro ⟨U,h⟩
    have a := (forget_eq_iff U E).mpr h.symm
    exact ⟨U.cls,a,fun _ b => forget_injective (b.trans a.symm)⟩

/-- The unitary quotient records exactly those marked classes whose
targets admit Hilbert models. -/
def unitarizableEquiv (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] :
    Mext B ≃ {x : MinimalMext B // x.IsUnitarizable} :=
  Equiv.ofBijective (fun x => ⟨forget x,(existsUnique_iff _).mp
    ⟨x,rfl,fun _ h => forget_injective h⟩⟩) (by
    constructor
    · exact fun _ _ h => forget_injective (congrArg Subtype.val h)
    · rintro ⟨y,h⟩
      obtain ⟨x,t,_⟩ := (existsUnique_iff y).mpr h
      exact ⟨x,Subtype.ext t⟩)

@[simp] theorem unitarizableEquiv_val (x : Mext B) : (unitarizableEquiv B x).val = forget x := rfl

end Mext
end CatLib.TensorCategory
