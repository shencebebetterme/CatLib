/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:51:03 +08:00
-/
module

public import CatLib.Modular.WZW.SurvivingMatrix
public import CatLib.Modular.WZW.LongestSupported

/-! # Finite support on the surviving alcove labels

Restrict the ambient trace quotient to the classes represented by
nonzero-dimensional alcove modules. The unit survives, so tensor
closure on these classes suffices to restrict the ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory Limits MonoidalCategory QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian

local instance (priority := high) : LocallyFinite ℂ h.AmbientQuotient :=
  h.projectedTensorCategory.toIsTensorCategory.toIsMultitensorCategory.toLocallyFinite

local instance (priority := high) : MonoidalLinear ℂ h.AmbientQuotient :=
  h.projectedTensorCategory.toIsTensorCategory.toIsMultitensorCategory.toMonoidalLinear

abbrev survivingSupport := Set.range h.survivingClasses

def survivingRepIso (a : h.Survivor) : (h.survivingClasses a).rep ≅ h.survivingLine a :=
  SimpleClass.repOfIso _

theorem surviving_mem (a : h.Survivor) : simpleSupport h.survivingSupport (h.survivingLine a) :=
  simpleSupport.range_mem h.survivingClasses h.survivingLine h.survivingRepIso a

def survivingVacuumIso : h.survivingLine h.survivingVacuum ≅ 𝟙_ h.AmbientQuotient := by
  let a := Weight.vacuum t k
  let : Simple (WeightModule.unit (t.quantumDatum k)) :=
    RingCategory.simpleUnit (C := t.WeightModules k) ℂ
  let e : a.alcoveModule ≅ 𝟙_ (t.WeightModules k) := a.simpleIso a.realizable (t.vacuum_highest k)
  let e' : a.integrableModule ≅ 𝟙_ (t.TypeOneModules k) := (typeOne _).isoMk e
  let e'' : h.line a ≅ 𝟙_ h.Modules := h.cactus.good.isoMk e'
  let i : h.ribbonLine a h.survivingVacuum.property ≅ 𝟙_ h.RibbonAmbient :=
    h.balancing.ribbonObjects.isoMk e''
  exact h.ambientProjection.mapIso i

/-- Every product of surviving lines has all simple summands in this same family. -/
def SurvivingClosed : Prop :=
  ∀ a b, simpleSupport h.survivingSupport (h.survivingLine a ⊗ h.survivingLine b)

theorem SurvivingClosed.of_decomposition
    (split : ∀ a b, ∃ n : ℕ, ∃ v : Fin n → h.Survivor,
      Nonempty (h.survivingLine a ⊗ h.survivingLine b ≅
        ⨁ fun j => h.survivingLine (v j))) : h.SurvivingClosed := by
  intro a b
  obtain ⟨_,v,⟨e⟩⟩ := split a b
  exact simpleSupport.range_mem_of_sum h.survivingClasses h.survivingLine h.survivingRepIso v e

theorem SurvivingClosed.of_resolutions
    (r : ∀ a b, Resolves h.survivingLine (h.survivingLine a ⊗ h.survivingLine b)) :
    h.SurvivingClosed := by
  intro a b i hi
  obtain ⟨n,v,p,q,eq⟩ := r a b
  obtain ⟨f,hf⟩ := hi
  by_contra hn
  have z (j : Fin n) : f ≫ p j = 0 := by
    by_contra ne
    exact hn (h.surviving_mem (v j) i ⟨_,ne⟩)
  apply hf
  rw [← Category.comp_id f, ← eq, Preadditive.comp_sum]
  simp only [← Category.assoc, z, zero_comp, Finset.sum_const_zero]

/-- The earlier all-label condition implies the surviving-label condition. -/
theorem TensorClosed.surviving {hw : ∀ a : Weight t k, a.HasAlcoveCharacter}
    (hc : h.TensorClosed hw) : h.SurvivingClosed := by
  intro a b i hi
  obtain ⟨c,rfl⟩ := hc a.val b.val i hi
  exact ⟨⟨c,h.dimension_ne_zero c (hw c)⟩,rfl⟩

namespace SurvivingClosed
variable {h} (hc : h.SurvivingClosed)

include hc in
theorem closed : simpleSupport.Closed h.survivingSupport :=
  simpleSupport.Closed.ofTensorRange ℂ h.projected_semisimple h.survivingClasses
    h.survivingLine h.survivingRepIso h.survivingVacuum h.survivingVacuumIso hc

/-- The finite, full additive subcategory supported by the surviving simples. -/
abbrev Supported (_ : h.SurvivingClosed) := (simpleSupport h.survivingSupport).FullSubcategory

instance ribbonFusion : RibbonFusionCategory ℂ hc.Supported :=
  simpleSupport.ribbonFusion ℂ h.survivingSupport h.projected_semisimple hc.closed h.projectedRibbon

local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian

def line (a : h.Survivor) : hc.Supported := ⟨h.survivingLine a, h.surviving_mem a⟩

def labels : h.Survivor ≃ SimpleClass hc.Supported :=
  (Equiv.ofInjective _ h.survivingClasses.injective).trans
    (simpleSupport.labelEquiv h.survivingSupport h.projected_semisimple)

def lineIso (a : h.Survivor) : (hc.labels a).rep ≅ hc.line a :=
  (simpleSupport h.survivingSupport).isoMk
    (simpleSupport.labelIso h.survivingSupport h.projected_semisimple
      ⟨h.survivingClasses a, Set.mem_range_self a⟩ ≪≫ h.survivingRepIso a)

instance simple_line (a : h.Survivor) : Simple (hc.line a) := Simple.of_iso (hc.lineIso a).symm

def vacuumIso : hc.line h.survivingVacuum ≅ 𝟙_ hc.Supported :=
  (simpleSupport h.survivingSupport).isoMk h.survivingVacuumIso

theorem labels_vacuum : hc.labels h.survivingVacuum = fusionUnitClass ℂ := by
  let e := hc.lineIso h.survivingVacuum ≪≫ hc.vacuumIso ≪≫ (fusionUnitClassRepIso ℂ).symm
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩

theorem trace_line (a : h.Survivor) :
    ((RibbonCategory.ribbon (C := hc.Supported)).trace (𝟙 (hc.line a))).asHom =
      h.dimension a.val • 𝟙 (𝟙_ hc.Supported) :=
  (simpleSupport h.survivingSupport).ι.map_injective (h.projected_dimension a.val a.property)

theorem twist_line (a : h.Survivor) :
    (RibbonCategory.ribbon (C := hc.Supported)).θ.hom.app (hc.line a) =
      a.val.twist • 𝟙 (hc.line a) :=
  (simpleSupport h.survivingSupport).ι.map_injective (h.projected_twist a.val a.property)

end SurvivingClosed
end CatLib.WZW.DynkinType.LongestAction
