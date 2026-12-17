/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:31:06 +08:00
-/
module

public import CatLib.Modular.WZW.LongestTwist
public import CatLib.Modular.WZW.AlcoveCharacter
public import CatLib.TensorCategory.Ribbon.SimpleGenerators
public import CatLib.TensorCategory.Ribbon.Subcategory

/-! # The ribbon subcategory for the longest-word crossing

Nonzero-dimensional simple modules satisfy the ribbon condition by
sphericality. Each such alcove line has the conformal twist. The Weyl
character identity implies that its dimension is the positive WZW sine
product, in particular for every minuscule weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

/-- Restrict to the objects on which the balancing respects duality. -/
abbrev RibbonAmbient := h.balancing.RibbonObjects

abbrev ambientTensorCategory : TensorCategory ℂ h.RibbonAmbient :=
  h.balancing.ribbonTensorCategory ℂ

abbrev ambientRibbon : RibbonStructure h.RibbonAmbient := h.balancing.ribbonRestriction

abbrev ambientRibbonCategory : RibbonCategory h.RibbonAmbient := h.balancing.ribbonCategory

theorem ambient_isTensorFunctor : IsTensorFunctor ℂ h.balancing.ribbonObjects.ι :=
  h.balancing.ribbonObjects_isTensorFunctor ℂ

theorem generated_le_ambient :
    RigidTensorClosure h.pivotal.nonzeroSimples ≤ h.balancing.ribbonObjects :=
  h.balancing.ribbonObjects_generated _
    (h.pivotal.nonzeroSimples_le_ribbonObjects ℂ h.traceSpherical.isSpherical)

theorem ambientTrace {X : h.RibbonAmbient} (f : X ⟶ X) :
    (h.ambientRibbon.trace f).asHom.hom = h.pivotal.leftTrace f.hom :=
  h.pivotal.pivotalBraidingTwist_trace f.hom

/-- On the unit of the braided category, evaluating at one extracts the scalar. -/
theorem unit_eq_smul_iff (f : 𝟙_ h.Modules ⟶ 𝟙_ h.Modules) (z : ℂ) :
    f = z • 𝟙 (𝟙_ h.Modules) ↔ f.hom.hom.val.hom.hom (1 : ℂ) = z := by
  let e := (TensorCategory.unitEndEquiv (k := ℂ) (C := h.Modules)).toLinearEquiv ≪≫ₗ
    End.linearEquiv
  obtain ⟨r,rfl⟩ := e.surjective f
  change e r = e z ↔ r * 1 = z
  rw [e.injective.eq_iff, mul_one]

theorem ambientTrace_eq_smul_iff {X : h.RibbonAmbient} (f : X ⟶ X) (z : ℂ) :
    (h.ambientRibbon.trace f).asHom = z • 𝟙 (𝟙_ h.RibbonAmbient) ↔
      (h.pivotal.leftTrace f.hom).hom.hom.val.hom.hom (1 : ℂ) = z := by
  rw [← h.unit_eq_smul_iff, ← h.ambientTrace]
  exact h.balancing.ribbonObjects.ι.map_injective.eq_iff.symm

/-- The pivotal dimension of the chosen representative before projection. -/
def dimension (a : Weight t k) : ℂ :=
  (h.pivotal.dim (h.line a)).asHom.hom.hom.val.hom.hom (1 : ℂ)

theorem dimension_eq_qdim (a : Weight t k) (ha : a.HasAlcoveCharacter) :
    h.dimension a = (a.qdim : ℂ) := by
  let : Fintype (h.line a).obj.obj.Index := a.alcoveFintype
  exact h.dim_eq_qdim (X := h.line a) a ha

theorem dimension_ne_zero (a : Weight t k) (ha : a.HasAlcoveCharacter) : h.dimension a ≠ 0 := by
  rw [h.dimension_eq_qdim a ha]
  exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'

theorem minuscule_dimension (a : Weight t k) (ha : a.IsMinuscule) :
    h.dimension a = (a.qdim : ℂ) :=
  h.dimension_eq_qdim a (a.hasAlcoveCharacter_of_minuscule ha)

theorem minuscule_ne_zero (a : Weight t k) (ha : a.IsMinuscule) : h.dimension a ≠ 0 :=
  h.dimension_ne_zero a (a.hasAlcoveCharacter_of_minuscule ha)

/-- The alcove simple lies in the full ribbon subcategory as soon as
its pivotal dimension is nonzero. -/
def ribbonLine (a : Weight t k) (ha : h.dimension a ≠ 0) : h.RibbonAmbient :=
  ⟨h.line a, h.pivotal.ribbonObjects_of_simple ℂ h.traceSpherical.isSpherical (h.line a)
    (fun e => ha (by unfold dimension; rw [e]; rfl))⟩

instance simple_ribbonLine (a : Weight t k) (ha : h.dimension a ≠ 0) :
    Simple (h.ribbonLine a ha) := by
  have := h.balancing.ribbonObjects_preservesLimits
  have : Simple (h.balancing.ribbonObjects.ι.obj (h.ribbonLine a ha)) := h.simple_line a
  exact h.balancing.ribbonObjects.ι.simple_of_simple_obj _

theorem ribbonLine_iso_iff (a b : Weight t k) (ha : h.dimension a ≠ 0) (hb : h.dimension b ≠ 0) :
    Nonempty (h.ribbonLine a ha ≅ h.ribbonLine b hb) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact (h.line_iso_iff a b).mp ⟨h.balancing.ribbonObjects.ι.mapIso e⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

theorem ribbonLine_twist (a : Weight t k) (ha : h.dimension a ≠ 0) :
    h.ambientRibbon.θ.hom.app (h.ribbonLine a ha) = a.twist • 𝟙 (h.ribbonLine a ha) :=
  h.balancing.ribbonObjects.ι.map_injective (h.line_twist a)

theorem ribbonLine_dimension (a : Weight t k) (ha : h.dimension a ≠ 0) :
    (h.ambientRibbon.trace (𝟙 (h.ribbonLine a ha))).asHom =
      h.dimension a • 𝟙 (𝟙_ h.RibbonAmbient) :=
  (h.ambientTrace_eq_smul_iff _ _).mpr rfl

/-- An arbitrary family of nonzero-dimensional labels embeds in the simple classes. -/
def ribbonLabels {ι : Type*} (a : ι ↪ Weight t k) (ha : ∀ i, h.dimension (a i) ≠ 0) :
    ι ↪ SimpleClass h.RibbonAmbient where
  toFun i := SimpleClass.of (h.ribbonLine (a i) (ha i))
  inj' i j e := a.injective ((h.ribbonLine_iso_iff _ _ (ha i) (ha j)).mp
    (SimpleClass.of_eq_iff.mp e))

end CatLib.WZW.DynkinType.LongestAction
