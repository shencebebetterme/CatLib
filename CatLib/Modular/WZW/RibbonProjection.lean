/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:45:29 +08:00
-/
module

public import CatLib.Modular.WZW.RibbonAmbient
public import CatLib.HopfAlgebra.Quantum.WeightSmall
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import CatLib.TensorCategory.Ribbon.Quotient

/-! # WZW labels in the semisimplified ambient category

The ribbon trace quotient of the full ambient category is a semisimple
ribbon tensor category. Nonzero-dimensional simple modules stay simple
and distinct there. This applies to all minuscule labels and, using the
root-series braiding, to every type A₁ alcove label. The ambient quotient
may have additional simple classes outside this family.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType) (k : ℕ) [BraidedCategory (t.WeightModules k)]

/-- The cyclic trace of the ambient ribbon category. -/
abbrev ambientCyclicTrace := (t.ambientRibbon k).toBraidingTwist.toPivotal.cyclicTrace ℂ

/-- The quotient by the radical of the full ambient trace pairing. -/
abbrev AmbientQuotient := (t.ambientCyclicTrace k).Quot

abbrev ambientProjection : t.RibbonAmbient k ⥤ t.AmbientQuotient k :=
  (t.ambientCyclicTrace k).project

instance ambientEssentiallySmall : EssentiallySmall.{0} (t.RibbonAmbient k) :=
  essentiallySmall_of_fully_faithful (t.weightBalancing k).ribbonObjects.ι

instance ambientLabelSmall : Small.{0} (t.ambientCyclicTrace k).Label := by
  have : EssentiallySmall.{0} (t.ambientCyclicTrace k).survives.FullSubcategory :=
    essentiallySmall_of_fully_faithful (t.ambientCyclicTrace k).survives.ι
  infer_instance

/-- The descended ribbon structure, with the original crossing and twist projected. -/
abbrev projectedRibbon : RibbonStructure (t.AmbientQuotient k) :=
  ((t.ambientRibbon k).ribbonQuotient ℂ).ribbon

abbrev projectedRibbonCategory : RibbonCategory (t.AmbientQuotient k) :=
  (t.ambientRibbon k).ribbonQuotient ℂ

/-- The ambient quotient is tensor and every object is a finite sum of simples. -/
abbrev projectedTensorCategory : TensorCategory ℂ (t.AmbientQuotient k) := by
  letI := t.ambientTensorCategory k
  exact (t.ambientRibbon k).toBraidingTwist.toPivotal.semisimplification ℂ
    (t.ambientRibbon k).isTraceSpherical

theorem projected_semisimple (X : t.AmbientQuotient k) :
    letI := t.projectedTensorCategory k
    IsFiniteSemisimple X := by
  let := t.ambientTensorCategory k
  exact (t.ambientCyclicTrace k).semisimple X

theorem projected_twist (X : t.RibbonAmbient k) (a : ℂ)
    (h : (t.weightBalancing k).θ.hom.app X.obj = a • 𝟙 X.obj) :
    (t.projectedRibbon k).θ.hom.app ((t.ambientProjection k).obj X) =
      a • 𝟙 ((t.ambientProjection k).obj X) := by
  have e : (t.ambientRibbon k).θ.hom.app X = a • 𝟙 X :=
    (t.weightBalancing k).ribbonObjects.ι.map_injective h
  change (t.ambientProjection k).map ((t.ambientRibbon k).θ.hom.app X) = _
  rw [e, Functor.map_smul]
  exact congrArg (a • ·) ((t.ambientProjection k).map_id X)

theorem projected_dimension (X : t.RibbonAmbient k) (a : ℂ)
    (h : ((t.ambientRibbon k).trace (𝟙 X)).asHom.hom.val.hom.hom (1 : ℂ) = a) :
    ((t.projectedRibbon k).trace (𝟙 ((t.ambientProjection k).obj X))).asHom =
      a • 𝟙 (𝟙_ (t.AmbientQuotient k)) := by
  rw [← (t.ambientProjection k).map_id]
  apply ((t.ambientRibbon k).ribbonQuotient_trace_eq_smul_iff ℂ _ a).mpr
  apply (t.ambientScalar_eq_iff k _ _).mp
  rw [t.ambientScalar_apply]
  exact h

theorem ambient_identity_ne_zero (X : t.RibbonAmbient k)
    (h : ((t.ambientRibbon k).trace (𝟙 X)).asHom.hom.val.hom.hom (1 : ℂ) ≠ 0) :
    (t.ambientCyclicTrace k).tr X (𝟙 X) ≠ 0 := by
  change ((t.ambientRibbon k).trace (𝟙 X)).asHom ≠ 0
  intro e
  apply h
  rw [← t.ambientScalar_apply, e, map_zero]

theorem simple_projected (X : t.RibbonAmbient k) [Simple X]
    (h : ((t.ambientRibbon k).trace (𝟙 X)).asHom.hom.val.hom.hom (1 : ℂ) ≠ 0) :
    Simple ((t.ambientProjection k).obj X) :=
  (t.ambientCyclicTrace k).simple_project (LocallyFinite.finite_length (k := ℂ) X)
    (indecomposable_of_simple X) (t.ambient_identity_ne_zero k X h)

theorem projected_iso_iff (X Y : t.RibbonAmbient k) [Simple X] [Simple Y]
    (h : ((t.ambientRibbon k).trace (𝟙 X)).asHom.hom.val.hom.hom (1 : ℂ) ≠ 0) :
    Nonempty ((t.ambientProjection k).obj X ≅ (t.ambientProjection k).obj Y) ↔
      Nonempty (X ≅ Y) :=
  (t.ambientCyclicTrace k).project_iso_iff (indecomposable_of_simple X)
    (indecomposable_of_simple Y) (t.ambient_identity_ne_zero k X h)

/-- The actual ambient quotient in type A₁, using the simple-root braiding. -/
abbrev AmbientQuotientA1 (k : ℕ) :=
  letI := braidingA1 k
  (DynkinType.A 1).AmbientQuotient k

instance projectedRibbonCategoryA1 (k : ℕ) : RibbonCategory (AmbientQuotientA1 k) :=
  letI := braidingA1 k
  (DynkinType.A 1).projectedRibbonCategory k

abbrev projectedRibbonA1 (k : ℕ) : RibbonStructure (AmbientQuotientA1 k) :=
  letI := braidingA1 k
  (DynkinType.A 1).projectedRibbon k

abbrev projectedTensorCategoryA1 (k : ℕ) : TensorCategory ℂ (AmbientQuotientA1 k) :=
  letI := braidingA1 k
  (DynkinType.A 1).projectedTensorCategory k

theorem projected_semisimple_A1 (k : ℕ) (X : AmbientQuotientA1 k) :
    letI := projectedTensorCategoryA1 k
    IsFiniteSemisimple X :=
  letI := braidingA1 k
  (DynkinType.A 1 le_rfl).projected_semisimple k X

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} [BraidedCategory (t.WeightModules k)]
  (a : Weight t k) (ha : a.IsMinuscule)

/-- The minuscule orbit representation after quotienting negligible morphisms. -/
abbrev projectedMinuscule : t.AmbientQuotient k :=
  (t.ambientProjection k).obj (a.minusculeRibbon ha)

instance simple_projectedMinuscule : Simple (a.projectedMinuscule ha) :=
  t.simple_projected k _ (by
    rw [a.minusculeRibbon_dimension ha]
    exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne')

theorem projectedMinuscule_dimension :
    ((t.projectedRibbon k).trace (𝟙 (a.projectedMinuscule ha))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (t.AmbientQuotient k)) :=
  t.projected_dimension k _ _ (a.minusculeRibbon_dimension ha)

theorem projectedMinuscule_iso_iff {b : Weight t k} (hb : b.IsMinuscule) :
    Nonempty (a.projectedMinuscule ha ≅ b.projectedMinuscule hb) ↔ a = b := by
  refine (t.projected_iso_iff k (a.minusculeRibbon ha) (b.minusculeRibbon hb) ?_).trans
    (a.minusculeRibbon_iso_iff ha hb)
  rw [a.minusculeRibbon_dimension ha]
  exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'

def projectedMinusculeClasses (t : DynkinType) (k : ℕ) [BraidedCategory (t.WeightModules k)] :
    {b : Weight t k // b.IsMinuscule} ↪ SimpleClass (t.AmbientQuotient k) where
  toFun b := SimpleClass.of (b.val.projectedMinuscule b.property)
  inj' b c h := Subtype.ext ((b.val.projectedMinuscule_iso_iff b.property c.property).mp
    (SimpleClass.of_eq_iff.mp h))

end Weight

namespace Weight
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ} (a : Weight A₁ k)

section
variable [BraidedCategory ((A₁).WeightModules k)]

abbrev projectedSimple_A1 : (A₁).AmbientQuotient k :=
  ((A₁).ambientProjection k).obj a.simpleRibbon_A1

instance simple_projectedSimple_A1 : Simple a.projectedSimple_A1 :=
  (A₁).simple_projected k a.simpleRibbon_A1 (by
    rw [a.simpleRibbon_A1_dimension]
    exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne')

theorem projectedSimple_A1_dimension :
    (((A₁).projectedRibbon k).trace (𝟙 a.projectedSimple_A1)).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ ((A₁).AmbientQuotient k)) :=
  (A₁).projected_dimension k _ _ a.simpleRibbon_A1_dimension

theorem projectedSimple_A1_iso_iff (b : Weight A₁ k) :
    Nonempty (a.projectedSimple_A1 ≅ b.projectedSimple_A1) ↔ a = b := by
  refine ((A₁).projected_iso_iff k a.simpleRibbon_A1 b.simpleRibbon_A1 ?_).trans
    (a.simpleRibbon_A1_iso_iff b)
  rw [a.simpleRibbon_A1_dimension]
  exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'

end

/-- Every A₁ alcove label survives for the explicit root-series braiding. -/
abbrev projectedAlcoveA1 : DynkinType.AmbientQuotientA1 k :=
  letI := DynkinType.braidingA1 k
  a.projectedSimple_A1

instance simple_projectedAlcoveA1 : Simple a.projectedAlcoveA1 :=
  letI := DynkinType.braidingA1 k
  a.simple_projectedSimple_A1

theorem projectedAlcoveA1_dimension :
    ((DynkinType.projectedRibbonA1 k).trace (𝟙 a.projectedAlcoveA1)).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (DynkinType.AmbientQuotientA1 k)) :=
  letI := DynkinType.braidingA1 k
  a.projectedSimple_A1_dimension

def projectedAlcoveClassesA1 (k : ℕ) :
    Weight A₁ k ↪ SimpleClass (DynkinType.AmbientQuotientA1 k) where
  toFun b := SimpleClass.of b.projectedAlcoveA1
  inj' b c h := by
    let := DynkinType.braidingA1 k
    exact (b.projectedSimple_A1_iso_iff c).mp (SimpleClass.of_eq_iff.mp h)

end Weight
end CatLib.WZW
