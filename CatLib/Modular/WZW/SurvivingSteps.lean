/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:53:47 +08:00
-/
module

public import CatLib.Modular.WZW.SurvivingGenerators

/-! # Fundamental products for the surviving alcove

Tensor closure for the nonzero-dimensional labels reduces to the outermost
layers, even without the Weyl character formula. An alcove summand of zero
dimension contributes a zero object after projection.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

local instance (priority := high) survivorStepQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

/-- A ribbon representative of any alcove simple projects either to one
of the surviving lines or to zero. Both possibilities have the prescribed support. -/
theorem projected_mem_surviving (a : Weight t k) (ha : h.balancing.ribbonObjects (h.line a)) :
    simpleSupport h.survivingSupport (h.ambientProjection.obj ⟨h.line a,ha⟩) := by
  by_cases hn : h.dimension a ≠ 0
  · exact h.surviving_mem ⟨a,hn⟩
  let X : h.RibbonAmbient := ⟨h.line a,ha⟩
  have := h.balancing.ribbonObjects_preservesLimits
  have : Simple (h.balancing.ribbonObjects.ι.obj X) := h.simple_line a
  have : Simple X := h.balancing.ribbonObjects.ι.simple_of_simple_obj X
  have z : IsZero (h.ambientProjection.obj X) := by
    apply (h.ambientCyclicTrace.isZero_project_iff (indecomposable_of_simple X)).mpr
    change (h.ambientRibbon.trace (𝟙 X)).asHom = 0
    rw [← zero_smul ℂ (𝟙 (𝟙_ h.RibbonAmbient)), h.ambientTrace_eq_smul_iff]
    exact not_ne_iff.mp hn
  rintro i ⟨f,hf⟩
  exact (hf (z.eq_of_tgt f 0)).elim

/-- A product of surviving lines of total level at most `k` cannot
acquire a simple constituent outside the surviving alcove. -/
theorem surviving_bounded_support (a b : h.Survivor)
    (hs : t.level a.val.val + t.level b.val.val ≤ k) :
    simpleSupport h.survivingSupport (h.survivingLine a ⊗ h.survivingLine b) := by
  obtain ⟨n,v,⟨e⟩⟩ := a.val.tensor_decomposition b.val hs
  let X := h.ribbonLine a.val a.property ⊗ h.ribbonLine b.val b.property
  let V := fun j => (v j).integrableModule
  have hr (j : Fin n) : h.balancing.ribbonObjects (h.line (v j)) := by
    let r : Retract (V j) (⨁ V) := ⟨biproduct.ι V j, biproduct.π V j, biproduct.ι_π_self _ _⟩
    let d := h.lineRetract (a := a.val) (b := b.val) (c := v j) (r.trans (Retract.ofIso e.symm))
    exact h.balancing.ribbonObjects.prop_of_mono d.i X.property
  let W : Fin n → h.RibbonAmbient := fun j => ⟨h.line (v j),hr j⟩
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have r := (Resolves.biproduct (S := V) (id : Fin n → Fin n)).of_retract (Retract.ofIso e)
  have d := Resolves.of_fullyFaithful F W X r
  exact (d.map h.ambientProjection).support (fun j => h.projected_mem_surviving (v j) (hr j))

theorem survivingClosed_iff_above {I : Type*} (g : I → Weight t k) (hg : Weight.AdditiveGenerators g) :
    h.SurvivingClosed ↔ ∀ (i : {j // h.dimension (g j) ≠ 0}) (a : h.Survivor),
      k < t.level (g i.val).val + t.level a.val.val →
      simpleSupport h.survivingSupport
        (h.survivingLine (h.survivingGenerator g i) ⊗ h.survivingLine a) := by
  refine ⟨fun closed i a _ => closed _ _, fun step => ?_⟩
  refine simpleSupport.tensor_of_generators h.survivingClasses h.survivingLine
    h.survivingRepIso h.projected_semisimple (h.survivingLine ∘ h.survivingGenerator g) ?_
    (h.generates_survivors g hg)
  intro i a
  rcases lt_or_ge k (t.level (g i.val).val + t.level a.val.val) with hi | hi
  · exact step i a hi
  · exact h.surviving_bounded_support (h.survivingGenerator g i) a hi

/-- No character hypothesis or a priori list of fusion coefficients is required. -/
theorem survivingClosed_iff_fundamental :
    h.SurvivingClosed ↔
      ∀ (i : {j : t.AllowedNode k // h.dimension (t.fundamental k j) ≠ 0}) (a : h.Survivor),
      k < t.comark i.val.val + t.level a.val.val →
      simpleSupport h.survivingSupport
        (h.survivingLine (h.survivingGenerator (t.fundamental k) i) ⊗ h.survivingLine a) := by
  rw [h.survivingClosed_iff_above _ (Weight.fundamental_generates t k)]
  simp only [fundamental, level_single]

end CatLib.WZW.DynkinType.LongestAction
