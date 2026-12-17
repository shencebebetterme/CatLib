/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:38:10 +08:00
-/
module

public import CatLib.Modular.WZW.LongestProjection
public import CatLib.TensorCategory.Ribbon.SupportedDual
public import CatLib.TensorCategory.Ribbon.GeneratorResolution

/-! # Finite support for the longest-word construction

The alcove-labelled quotient lines define a ribbon fusion subcategory as
soon as their tensor products stay supported on the alcove. The unit is the
simple vacuum and dual closure follows from finite tensor support. Tensor
closure can be checked before quotienting by splitting off negligible objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory Limits MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)

local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian

local instance (priority := high) : LocallyFinite ℂ h.AmbientQuotient :=
  h.projectedTensorCategory.toIsTensorCategory.toIsMultitensorCategory.toLocallyFinite

local instance (priority := high) : MonoidalLinear ℂ h.AmbientQuotient :=
  h.projectedTensorCategory.toIsTensorCategory.toIsMultitensorCategory.toMonoidalLinear

/-- The unprojected family of ribbon simples. -/
abbrev ribbonAlcove (a : Weight t k) := h.ribbonLine a (h.dimension_ne_zero a (hw a))

abbrev support := Set.range (h.projectedAlcoveClasses hw)

def projectedRepIso (a : Weight t k) :
    (h.projectedAlcoveClasses hw a).rep ≅ h.projectedAlcove hw a :=
  SimpleClass.repOfIso _

theorem projected_mem (a : Weight t k) : simpleSupport (h.support hw) (h.projectedAlcove hw a) :=
  simpleSupport.range_mem (h.projectedAlcoveClasses hw) (h.projectedAlcove hw)
    (h.projectedRepIso hw) a

/-- The trivial representation is the distinguished simple of weight zero. -/
def projectedVacuumIso :
    h.projectedAlcove hw (Weight.vacuum t k) ≅ 𝟙_ h.AmbientQuotient := by
  let a := Weight.vacuum t k
  let : Simple (WeightModule.unit (t.quantumDatum k)) :=
    RingCategory.simpleUnit (C := t.WeightModules k) ℂ
  let e : a.alcoveModule ≅ 𝟙_ (t.WeightModules k) := a.simpleIso a.realizable (t.vacuum_highest k)
  let e' : a.integrableModule ≅ 𝟙_ (t.TypeOneModules k) := (typeOne _).isoMk e
  let e'' : h.line a ≅ 𝟙_ h.Modules := h.cactus.good.isoMk e'
  let i : h.ribbonAlcove hw a ≅ 𝟙_ h.RibbonAmbient := h.balancing.ribbonObjects.isoMk e''
  exact h.ambientProjection.mapIso i

/-- No additional simple classes occur in the tensor products of projected lines. -/
def TensorClosed : Prop :=
  ∀ a b, simpleSupport (h.support hw) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b)

theorem TensorClosed.of_decomposition
    (split : ∀ a b, ∃ n : ℕ, ∃ v : Fin n → Weight t k,
      Nonempty (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b ≅
        ⨁ fun j => h.projectedAlcove hw (v j))) : h.TensorClosed hw := by
  intro a b
  obtain ⟨_,v,⟨e⟩⟩ := split a b
  exact simpleSupport.range_mem_of_sum (h.projectedAlcoveClasses hw) (h.projectedAlcove hw)
    (h.projectedRepIso hw) v e

theorem TensorClosed.of_resolutions
    (r : ∀ a b, Resolves (h.projectedAlcove hw) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b)) :
    h.TensorClosed hw := by
  intro a b i hi
  obtain ⟨n,v,p,q,eq⟩ := r a b
  obtain ⟨f,hf⟩ := hi
  by_contra hn
  have z (j : Fin n) : f ≫ p j = 0 := by
    by_contra ne
    exact hn (h.projected_mem hw (v j) i ⟨_,ne⟩)
  apply hf
  rw [← Category.comp_id f, ← eq, Preadditive.comp_sum]
  simp only [← Category.assoc, z, zero_comp, Finset.sum_const_zero]

/-- Split each product into an arbitrary list of alcove simples and an object
with identically zero trace. Multiplicities need not be specified beforehand. -/
theorem TensorClosed.of_split
    (split : ∀ a b, ∃ (n : ℕ) (v : Fin n → Weight t k) (Z : h.RibbonAmbient),
      (∀ f : Z ⟶ Z, h.ambientCyclicTrace.tr Z f = 0) ∧
      Nonempty (h.ribbonAlcove hw a ⊗ h.ribbonAlcove hw b ≅
        (⨁ fun j => h.ribbonAlcove hw (v j)) ⊞ Z)) : h.TensorClosed hw := by
  apply TensorClosed.of_resolutions
  intro a b
  obtain ⟨_,v,Z,hz,⟨e⟩⟩ := split a b
  exact h.ambientCyclicTrace.resolves_of_split (h.ribbonAlcove hw) v e hz

namespace TensorClosed
variable {h hw} (hc : h.TensorClosed hw)

include hc in
theorem closed : simpleSupport.Closed (h.support hw) :=
  simpleSupport.Closed.ofTensorRange ℂ h.projected_semisimple (h.projectedAlcoveClasses hw)
    (h.projectedAlcove hw) (h.projectedRepIso hw) (Weight.vacuum t k) (h.projectedVacuumIso hw) hc

/-- The finite, full additive subcategory supported on the alcove. -/
abbrev Supported (_ : h.TensorClosed hw) := (simpleSupport (h.support hw)).FullSubcategory

instance ribbonFusion : RibbonFusionCategory ℂ hc.Supported :=
  simpleSupport.ribbonFusion ℂ (h.support hw) h.projected_semisimple hc.closed h.projectedRibbon

local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian

def line (a : Weight t k) : hc.Supported := ⟨h.projectedAlcove hw a, h.projected_mem hw a⟩

def labels : Weight t k ≃ SimpleClass hc.Supported :=
  (Equiv.ofInjective _ (h.projectedAlcoveClasses hw).injective).trans
    (simpleSupport.labelEquiv (h.support hw) h.projected_semisimple)

def lineIso (a : Weight t k) : (hc.labels a).rep ≅ hc.line a :=
  (simpleSupport (h.support hw)).isoMk
    (simpleSupport.labelIso (h.support hw) h.projected_semisimple
      ⟨h.projectedAlcoveClasses hw a, Set.mem_range_self a⟩ ≪≫ h.projectedRepIso hw a)

instance simple_line (a : Weight t k) : Simple (hc.line a) := Simple.of_iso (hc.lineIso a).symm

def vacuumIso : hc.line (Weight.vacuum t k) ≅ 𝟙_ hc.Supported :=
  (simpleSupport (h.support hw)).isoMk (h.projectedVacuumIso hw)

theorem labels_vacuum : hc.labels (Weight.vacuum t k) = fusionUnitClass ℂ := by
  let e := hc.lineIso (Weight.vacuum t k) ≪≫ hc.vacuumIso ≪≫ (fusionUnitClassRepIso ℂ).symm
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩

theorem trace_line (a : Weight t k) :
    ((RibbonCategory.ribbon (C := hc.Supported)).trace (𝟙 (hc.line a))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ hc.Supported) :=
  (simpleSupport (h.support hw)).ι.map_injective (h.projectedAlcove_dimension hw a)

theorem twist_line (a : Weight t k) :
    (RibbonCategory.ribbon (C := hc.Supported)).θ.hom.app (hc.line a) = a.twist • 𝟙 (hc.line a) :=
  (simpleSupport (h.support hw)).ι.map_injective (h.projectedAlcove_twist hw a)

end TensorClosed
end CatLib.WZW.DynkinType.LongestAction
