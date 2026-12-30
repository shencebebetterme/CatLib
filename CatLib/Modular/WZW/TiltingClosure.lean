/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:31:34 +08:00
-/
module

public import CatLib.Modular.WZW.AllTypes
public import CatLib.Modular.WZW.AlcoveSemisimple

/-! # The additive rigid tensor category generated before semisimplification

Use the alcove representations themselves as generators, in the ribbon
subcategory of type-one modules, before killing negligible maps. This
construction uses direct summands of tensor words. It does not require a
choice of Weyl filtrations or an assumption about their tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

/-- Generators of the alcove tensor category in the unquotiented ambient category. -/
def alcoveGenerators : ObjectProperty h.RibbonAmbient :=
  fun X => ∃ a : h.Survivor, X = h.ribbonLine a.val a.property

abbrev alcoveClosure := RigidTensorClosure h.alcoveGenerators

/-- The full category of sums and summands of rigid tensor words in alcove modules. -/
abbrev AlcoveTensors := h.alcoveClosure.FullSubcategory

instance alcoveRigid : RigidCategory h.AlcoveTensors :=
  RigidTensorClosure.rigid h.alcoveGenerators

/-- Restrict the longest-word braiding and the corresponding pivotal twist. -/
def alcoveRibbon : RibbonStructure h.AlcoveTensors :=
  FullRibbonSubcategory.ribbon h.alcoveClosure (RigidTensorClosure.dual _) h.ambientRibbon

theorem alcoveTrace {X : h.AlcoveTensors} (f : X ⟶ X) :
    (h.alcoveRibbon.trace f).asHom.hom = (h.ambientRibbon.trace f.hom).asHom := rfl

/-- Every integral label is available without an extra survival hypothesis. -/
def alcoveTensor (a : Weight t k) : h.AlcoveTensors :=
  let b : h.Survivor := ⟨a,h.dimension_ne_zero a (t.characters a)⟩
  ⟨h.ribbonLine a b.property, .of_mem ⟨b,rfl⟩⟩

theorem alcoveTensor_twist (a : Weight t k) :
    h.alcoveRibbon.θ.hom.app (h.alcoveTensor a) = a.twist • 𝟙 (h.alcoveTensor a) :=
  h.alcoveClosure.ι.map_injective (h.ribbonLine_twist a (h.dimension_ne_zero a (t.characters a)))

theorem alcoveTensor_dimension (a : Weight t k) :
    (h.alcoveRibbon.trace (𝟙 (h.alcoveTensor a))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ h.AlcoveTensors) := by
  rw [← t.quantum_dimension h a]
  exact h.alcoveClosure.ι.map_injective (h.ribbonLine_dimension a (h.dimension_ne_zero a (t.characters a)))

local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian

variable {h} (hc : h.SurvivingClosed)

include hc in
/-- Projecting an arbitrary summand of a tensor word introduces no new simples. -/
theorem SurvivingClosed.projects {X : h.RibbonAmbient} (hx : h.alcoveClosure X) :
    simpleSupport h.survivingSupport (h.ambientProjection.obj X) := by
  let P := simpleSupport h.survivingSupport
  let : P.IsMonoidal := simpleSupport.monoidal _ h.projected_semisimple hc.closed
  induction hx with
  | of_mem hX =>
    obtain ⟨a,rfl⟩ := hX
    exact h.surviving_mem a
  | unit => exact hc.closed.unit
  | tensor _ _ ih₁ ih₂ => exact ObjectProperty.prop_tensor (Q := P) ih₁ ih₂
  | leftDual _ ih =>
    exact (simpleSupport.dual_closed _ h.projected_semisimple hc.closed ih).1
  | rightDual _ ih =>
    exact (simpleSupport.dual_closed _ h.projected_semisimple hc.closed ih).2
  | retract r _ ih => exact P.prop_of_mono (r.map h.ambientProjection).i ih
  | product p _ ih =>
    exact P.prop_of_isLimit (isLimitOfPreserves h.ambientProjection p.isLimit) ih

include hc in
/-- An indecomposable summand survives exactly when it was itself an alcove module,
already before quotienting. The ambient category can have further simple objects. -/
theorem SurvivingClosed.survives_iff {X : h.RibbonAmbient} (hx : h.alcoveClosure X)
    (d : Indecomposable X) :
    h.ambientCyclicTrace.tr X (𝟙 X) ≠ 0 ↔
      ∃ a : h.Survivor, Nonempty (X ≅ h.ribbonLine a.val a.property) := by
  constructor
  · intro ne
    have : Simple (h.ambientProjection.obj X) :=
      h.ambientCyclicTrace.simple_project (LocallyFinite.finite_length ℂ X) d ne
    let i := SimpleClass.of (h.ambientProjection.obj X)
    let e : i.rep ≅ h.ambientProjection.obj X := SimpleClass.repOfIso _
    obtain ⟨a,ha⟩ := hc.projects hx i ⟨e.hom, (isIso_iff_nonzero _).mp inferInstance⟩
    refine ⟨a, (h.ambientCyclicTrace.project_iso_iff d (indecomposable_of_simple _) ne).mp
      ⟨e.symm ≪≫ eqToIso (congrArg SimpleClass.rep ha.symm) ≪≫ h.survivingRepIso a⟩⟩
  · rintro ⟨a,⟨e⟩⟩ eq
    apply h.identity_ne_zero a.val a.property
    rw [← e.inv_hom_id, h.ambientCyclicTrace.cyclic, e.hom_inv_id, eq]

end CatLib.WZW.DynkinType.LongestAction
