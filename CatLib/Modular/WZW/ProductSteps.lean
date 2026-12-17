/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:08:48 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeProduct
public import CatLib.Modular.WZW.FundamentalSteps
public import CatLib.Modular.WZW.SurvivingSteps

/-! # Removing only the first-wall summands of a single product

An explicit decomposition suffices if the vacuum probe vanishes on
its actual wall constituents. Other wall weights play no role.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

local instance (priority := high) productQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

/-- A type-one simple of zero vacuum probe vanishes whenever it belongs
to the full ribbon subcategory. -/
theorem projected_zero_of_probe (X : h.RibbonAmbient) [Simple X.obj.obj]
    (hz : t.probeValue k X.obj.obj 0 = 0) : IsZero (h.ambientProjection.obj X) := by
  have := h.cactus.preservesLimits
  have := h.balancing.ribbonObjects_preservesLimits
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have : Simple (F.obj X) := inferInstanceAs (Simple X.obj.obj)
  have : Simple X := F.simple_of_simple_obj X
  apply (h.ambientCyclicTrace.isZero_project_iff (indecomposable_of_simple X)).mpr
  change (h.ambientRibbon.trace (𝟙 X)).asHom = 0
  rw [← zero_smul ℂ (𝟙 (𝟙_ h.RibbonAmbient)), h.ambientTrace_eq_smul_iff, h.trace]
  rw [probeValue_zero] at hz
  change ((t.typeOnePivotal k).leftTrace (𝟙 X.obj.obj)).hom.val.hom.hom (1 : ℂ) = 0 at hz
  rw [typeOneTrace] at hz
  exact hz

/-- A decomposition in the type-one category with zero vacuum probes for
the wall summands gives the desired support after projection. -/
theorem support_of_closed_decomposition (hk : 1 ≤ k)
    (S : Set (SimpleClass h.AmbientQuotient))
    (inside : ∀ (a : Weight t k) (hr : h.balancing.ribbonObjects (h.line a)),
      simpleSupport S (h.ambientProjection.obj ⟨h.line a,hr⟩))
    (a b : Weight t k) (ha : h.dimension a ≠ 0) (hb : h.dimension b ≠ 0)
    {n : ℕ} (v : Fin n → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun j => (v j).closedModule hk)
    (hz : ∀ j, t.level (v j).val = k+1 → t.probeValue k ((v j).closedModule hk) 0 = 0) :
    simpleSupport S (h.projected a ha ⊗ h.projected b hb) := by
  let X := h.ribbonLine a ha ⊗ h.ribbonLine b hb
  let V := fun j => (v j).closedModule hk
  let r (j : Fin n) : Retract (V j) X.obj.obj :=
    (show Retract (V j) (⨁ V) from
      ⟨biproduct.ι V j, biproduct.π V j, biproduct.ι_π_self _ _⟩).trans (Retract.ofIso e.symm)
  have hg (j : Fin n) : h.cactus.good (V j) :=
    h.cactus.good.prop_of_mono (r j).i X.obj.property
  have hr (j : Fin n) : h.balancing.ribbonObjects ⟨V j,hg j⟩ :=
    h.balancing.ribbonObjects.prop_of_mono
      (liftRetract h.cactus.good.ι ⟨V j,hg j⟩ X.obj (r j)).i X.property
  let W : Fin n → h.RibbonAmbient := fun j => ⟨⟨V j,hg j⟩,hr j⟩
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have d := (Resolves.biproduct (S := V) (id : Fin n → Fin n)).of_retract (Retract.ofIso e)
  have q := Resolves.of_fullyFaithful F W X d
  refine (q.map h.ambientProjection).support (fun j => ?_)
  by_cases hj : t.level (v j).val ≤ k
  · exact inside ⟨(v j).val,hj⟩ (hr j)
  have he := (v j).property
  have : Simple (W j).obj.obj := (v j).simple_closed hk
  have z := h.projected_zero_of_probe (W j) (hz j (by omega))
  rintro i ⟨f,hf⟩
  exact (hf (z.eq_of_tgt f 0)).elim

theorem surviving_support_of_decomposition (hk : 1 ≤ k)
    (a b : h.Survivor) {n : ℕ} (v : Fin n → Weight t (k+1))
    (e : a.val.integrableModule ⊗ b.val.integrableModule ≅ ⨁ fun j => (v j).closedModule hk)
    (hz : ∀ j, t.level (v j).val = k+1 → t.probeValue k ((v j).closedModule hk) 0 = 0) :
    simpleSupport h.survivingSupport (h.survivingLine a ⊗ h.survivingLine b) :=
  h.support_of_closed_decomposition hk _ h.projected_mem_surviving
    a.val b.val a.property b.property v e hz

theorem tensor_support_of_decomposition (hw : ∀ a : Weight t k, a.HasAlcoveCharacter) (hk : 1 ≤ k)
    (a b : Weight t k) {n : ℕ} (v : Fin n → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun j => (v j).closedModule hk)
    (hz : ∀ j, t.level (v j).val = k+1 → t.probeValue k ((v j).closedModule hk) 0 = 0) :
    simpleSupport (h.support hw) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b) :=
  h.support_of_closed_decomposition hk _ (fun x _ => h.projected_mem hw x)
    a b (h.dimension_ne_zero a (hw a)) (h.dimension_ne_zero b (hw b)) v e hz

end CatLib.WZW.DynkinType.LongestAction
