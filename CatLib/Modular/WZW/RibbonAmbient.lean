/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:40:11 +08:00
-/
module

public import CatLib.Modular.WZW.Spherical
public import CatLib.Modular.WZW.RootBraiding
public import CatLib.Modular.WZW.MinusculeCharacter
public import CatLib.Modular.WZW.HighestRankOneTrace
public import CatLib.TensorCategory.Ribbon.SimpleGenerators
public import CatLib.TensorCategory.Ribbon.Subcategory

/-! # The ribbon ambient category for WZW modules

Given a braiding on integral weight modules, use the spherical pivot
to select the full ribbon subcategory. This retains the abelian and
tensor structures and contains the additive rigid tensor closure of all
nonzero-dimensional simples. Every minuscule module belongs to it.
In type A₁ the simple-root braiding supplies the braiding and every
integrable highest-weight module belongs to this category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType) (k : ℕ) [BraidedCategory (t.WeightModules k)]

/-- Balancing compatible with the distinguished WZW pivot. -/
abbrev weightBalancing := pivotalBraidingTwist (t.weightPivotal k)

/-- The full subcategory on which the WZW balancing respects duals. -/
abbrev RibbonAmbient := (t.weightBalancing k).RibbonObjects

abbrev ambientTensorCategory : TensorCategory ℂ (t.RibbonAmbient k) :=
  (t.weightBalancing k).ribbonTensorCategory ℂ

abbrev ambientRibbon : RibbonStructure (t.RibbonAmbient k) :=
  (t.weightBalancing k).ribbonRestriction

abbrev ambientRibbonCategory : RibbonCategory (t.RibbonAmbient k) :=
  (t.weightBalancing k).ribbonCategory

/-- The full inclusion preserves the tensor structure and short exact sequences. -/
theorem ambient_isTensorFunctor : IsTensorFunctor ℂ (t.weightBalancing k).ribbonObjects.ι :=
  (t.weightBalancing k).ribbonObjects_isTensorFunctor ℂ

theorem ambientTwist (X : t.RibbonAmbient k) :
    ((t.ambientRibbon k).θ.hom.app X).hom = (t.weightBalancing k).θ.hom.app X.obj := rfl

/-- The ribbon trace restricts the trace with insertion of the original pivot. -/
theorem ambientTrace {X : t.RibbonAmbient k} (f : X ⟶ X) :
    ((t.ambientRibbon k).trace f).asHom.hom = (t.weightPivotal k).leftTrace f.hom :=
  (t.weightPivotal k).pivotalBraidingTwist_trace f.hom

theorem ambientDimension (X : t.RibbonAmbient k) :
    ((t.ambientRibbon k).trace (𝟙 X)).asHom.hom = ((t.weightPivotal k).dim X.obj).asHom :=
  (t.ambientTrace k (𝟙 X)).trans ((t.weightPivotal k).leftTrace_id X.obj)

/-- Scalar extraction for unit endomorphisms in the ambient ribbon category. -/
def ambientScalar : (𝟙_ (t.RibbonAmbient k) ⟶ 𝟙_ (t.RibbonAmbient k)) ≃ₗ[ℂ] ℂ :=
  ((TensorCategory.unitEndEquiv (k := ℂ) (C := t.RibbonAmbient k)).toLinearEquiv ≪≫ₗ
    End.linearEquiv).symm

theorem ambientScalar_eq_iff (f : 𝟙_ (t.RibbonAmbient k) ⟶ 𝟙_ (t.RibbonAmbient k)) (a : ℂ) :
    t.ambientScalar k f = a ↔ f = a • 𝟙 (𝟙_ (t.RibbonAmbient k)) :=
  (t.ambientScalar k).toEquiv.eq_symm_apply.symm

theorem ambientScalar_apply (f : 𝟙_ (t.RibbonAmbient k) ⟶ 𝟙_ (t.RibbonAmbient k)) :
    t.ambientScalar k f = f.hom.val.hom.hom (1 : ℂ) := by
  have e := (t.ambientScalar_eq_iff k f _).mp rfl
  conv => rhs; rw [e]
  exact (mul_one _).symm

theorem ambientScalar_dimension (X : t.RibbonAmbient k) :
    t.ambientScalar k ((t.ambientRibbon k).trace (𝟙 X)).asHom =
      ((t.weightPivotal k).dim X.obj).asHom.val.hom.hom (1 : ℂ) := by
  rw [ambientScalar_apply, ambientDimension]
  rfl

theorem simple_ambient (X : t.RibbonAmbient k) [Simple X.obj] : Simple X := by
  let F := (t.weightBalancing k).ribbonObjects.ι
  have : PreservesFiniteLimits F := (t.weightBalancing k).ribbonObjects_preservesLimits
  have : Simple (F.obj X) := inferInstanceAs (Simple X.obj)
  exact F.simple_of_simple_obj X

theorem generated_le_ambient :
    RigidTensorClosure (t.weightPivotal k).nonzeroSimples ≤
      (t.weightBalancing k).ribbonObjects :=
  (t.weightBalancing k).ribbonObjects_generated _
    ((t.weightPivotal k).nonzeroSimples_le_ribbonObjects ℂ (t.weightPivotal_isSpherical k))

/-- Realize a simple module of known nonzero pivotal dimension in the ambient category. -/
def ambientSimple (X : t.WeightModules k) [Simple X]
    (h : ((t.weightPivotal k).dim X).asHom.val.hom.hom (1 : ℂ) ≠ 0) :
    t.RibbonAmbient k :=
  ⟨X, (t.weightPivotal k).ribbonObjects_of_simple ℂ (t.weightPivotal_isSpherical k) X
    (fun e => h (by rw [e]; rfl))⟩

instance simple_ambientSimple (X : t.WeightModules k) [Simple X]
    (h : ((t.weightPivotal k).dim X).asHom.val.hom.hom (1 : ℂ) ≠ 0) :
    Simple (t.ambientSimple k X h) := by
  have : Simple (t.ambientSimple k X h).obj := inferInstanceAs (Simple X)
  exact t.simple_ambient k _

/-- The A₁ ambient category with its explicit simple-root braiding. -/
abbrev RibbonAmbientA1 (k : ℕ) :=
  letI := braidingA1 k
  (DynkinType.A 1).RibbonAmbient k

instance ambientRibbonCategoryA1 (k : ℕ) : RibbonCategory (RibbonAmbientA1 k) :=
  letI := braidingA1 k
  (DynkinType.A 1).ambientRibbonCategory k

abbrev ambientRibbonA1 (k : ℕ) : RibbonStructure (RibbonAmbientA1 k) :=
  letI := braidingA1 k
  (DynkinType.A 1).ambientRibbon k

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} [BraidedCategory (t.WeightModules k)]
  (a : Weight t k) (ha : a.IsMinuscule)

/-- The minuscule orbit representation with its ribbon structure. -/
def minusculeRibbon : t.RibbonAmbient k :=
  t.ambientSimple k (a.minusculeModule ha) (a.minuscule_pivotalDim_ne_zero ha)

instance simple_minusculeRibbon : Simple (a.minusculeRibbon ha) := by
  unfold minusculeRibbon
  infer_instance

theorem minusculeRibbon_dimension :
    ((t.ambientRibbon k).trace (𝟙 (a.minusculeRibbon ha))).asHom.hom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) := by
  rw [t.ambientDimension]
  exact a.minuscule_pivotalDim ha

theorem minusculeRibbon_iso_iff {b : Weight t k} (hb : b.IsMinuscule) :
    Nonempty (a.minusculeRibbon ha ≅ b.minusculeRibbon hb) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact (a.minuscule_iso_iff ha hb).mp ⟨(t.weightBalancing k).ribbonObjects.ι.mapIso e⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- All minuscule labels give distinct simple classes in the ambient category. -/
def minusculeRibbonClasses (t : DynkinType) (k : ℕ) [BraidedCategory (t.WeightModules k)] :
    {b : Weight t k // b.IsMinuscule} ↪ SimpleClass (t.RibbonAmbient k) where
  toFun b := SimpleClass.of (b.val.minusculeRibbon b.property)
  inj' b c h := Subtype.ext ((b.val.minusculeRibbon_iso_iff b.property c.property).mp
    (SimpleClass.of_eq_iff.mp h))

end Weight

namespace Weight
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ} (a : Weight A₁ k)

section
variable [BraidedCategory ((A₁).WeightModules k)]

/-- The actual graded highest-weight quotient in the ribbon ambient category. -/
def highestRibbon_A1 : (A₁).RibbonAmbient k :=
  (A₁).ambientSimple k a.highestModule_A1 (by
    rw [a.highestModule_A1_pivotalDim]
    exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne')

/-- The chosen simple representative, with the same pivotal dimension. -/
def simpleRibbon_A1 : (A₁).RibbonAmbient k := by
  letI : Simple (a.simpleModule a.realizable_A) := a.simple_simpleModule a.realizable_A
  exact (A₁).ambientSimple k (a.simpleModule a.realizable_A) (by
    rw [a.simpleModule_A1_pivotalDim]
    exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne')

instance simple_highestRibbon_A1 : Simple a.highestRibbon_A1 := by
  have : Simple a.highestRibbon_A1.obj := a.simple_highestModule_A1
  exact (A₁).simple_ambient k _

instance simple_simpleRibbon_A1 : Simple a.simpleRibbon_A1 := by
  have : Simple a.simpleRibbon_A1.obj := a.simple_simpleModule a.realizable_A
  exact (A₁).simple_ambient k _

def simpleRibbonIso_A1 : a.simpleRibbon_A1 ≅ a.highestRibbon_A1 :=
  ((A₁).weightBalancing k).ribbonObjects.isoMk a.simpleIso_A1

theorem highestRibbon_A1_dimension :
    (((A₁).ambientRibbon k).trace (𝟙 a.highestRibbon_A1)).asHom.hom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) := by
  rw [DynkinType.ambientDimension]
  exact a.highestModule_A1_pivotalDim

theorem simpleRibbon_A1_dimension :
    (((A₁).ambientRibbon k).trace (𝟙 a.simpleRibbon_A1)).asHom.hom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) := by
  rw [DynkinType.ambientDimension]
  exact a.simpleModule_A1_pivotalDim

theorem simpleRibbon_A1_iso_iff (b : Weight A₁ k) :
    Nonempty (a.simpleRibbon_A1 ≅ b.simpleRibbon_A1) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact (a.simpleModule_iso_iff a.realizable_A b.realizable_A).mp
      ⟨((A₁).weightBalancing k).ribbonObjects.ι.mapIso e⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

end

/-- A₁ alcove labels give simple objects for the explicit root-series braiding. -/
abbrev alcoveRibbonA1 : DynkinType.RibbonAmbientA1 k :=
  letI := DynkinType.braidingA1 k
  a.simpleRibbon_A1

instance simple_alcoveRibbonA1 : Simple a.alcoveRibbonA1 :=
  letI := DynkinType.braidingA1 k
  a.simple_simpleRibbon_A1

set_option maxRecDepth 4096 in
theorem alcoveRibbonA1_dimension :
    ((DynkinType.ambientRibbonA1 k).trace (𝟙 a.alcoveRibbonA1)).asHom.hom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) :=
  letI := DynkinType.braidingA1 k
  a.simpleRibbon_A1_dimension

/-- The ribbon ambient category contains all the distinct A₁ alcove lines. -/
def alcoveRibbonClassesA1 (k : ℕ) :
    Weight A₁ k ↪ SimpleClass (DynkinType.RibbonAmbientA1 k) where
  toFun b := SimpleClass.of b.alcoveRibbonA1
  inj' b c h := by
    let := DynkinType.braidingA1 k
    exact (b.simpleRibbon_A1_iso_iff c).mp (SimpleClass.of_eq_iff.mp h)

end Weight
end CatLib.WZW
