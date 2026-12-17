/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:32:13 +08:00
-/
module

public import CatLib.Modular.WZW.LongestRibbon
public import CatLib.HopfAlgebra.Quantum.WeightSmall
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import CatLib.TensorCategory.Ribbon.Quotient

/-! # Alcove lines in the ribbon trace quotient

The full ribbon subcategory admits a semisimple quotient by negligible
morphisms. The alcove lines of nonzero pivotal dimension give distinct
simple classes there, with unchanged twist, dimension and Hopf link.
The image includes every minuscule label and includes the full alcove
under the Weyl character formula for the chosen simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

abbrev ambientCyclicTrace := h.ambientRibbon.toBraidingTwist.toPivotal.cyclicTrace ℂ

/-- The ambient semisimplification can have additional simples beyond the alcove. -/
abbrev AmbientQuotient := h.ambientCyclicTrace.Quot

abbrev ambientProjection : h.RibbonAmbient ⥤ h.AmbientQuotient := h.ambientCyclicTrace.project

instance ambientEssentiallySmall : EssentiallySmall.{0} h.RibbonAmbient :=
  essentiallySmall_of_fully_faithful
    (h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι ⋙ (typeOne (t.quantumDatum k)).ι)

instance ambientLabelSmall : Small.{0} h.ambientCyclicTrace.Label := by
  have : EssentiallySmall.{0} h.ambientCyclicTrace.survives.FullSubcategory :=
    essentiallySmall_of_fully_faithful h.ambientCyclicTrace.survives.ι
  infer_instance

abbrev projectedRibbonCategory : RibbonCategory h.AmbientQuotient :=
  h.ambientRibbon.ribbonQuotient ℂ

abbrev projectedRibbon : RibbonStructure h.AmbientQuotient := h.projectedRibbonCategory.ribbon

abbrev projectedTensorCategory : TensorCategory ℂ h.AmbientQuotient := by
  letI := h.ambientTensorCategory
  exact h.ambientRibbon.toBraidingTwist.toPivotal.semisimplification ℂ
    h.ambientRibbon.isTraceSpherical

theorem projected_semisimple (X : h.AmbientQuotient) :
    letI := h.projectedTensorCategory
    IsFiniteSemisimple X := by
  let := h.ambientTensorCategory
  exact h.ambientCyclicTrace.semisimple X

/-- Scalar trace formulas in the quotient reduce to matrix calculations on
the original type-one representations. -/
theorem projected_trace_eq_smul_iff {X : h.RibbonAmbient} (f : X ⟶ X) (z : ℂ) :
    (h.projectedRibbon.trace (h.ambientProjection.map f)).asHom = z • 𝟙 (𝟙_ h.AmbientQuotient) ↔
      (h.pivotal.leftTrace f.hom).hom.hom.val.hom.hom (1 : ℂ) = z :=
  (h.ambientRibbon.ribbonQuotient_trace_eq_smul_iff ℂ f z).trans (h.ambientTrace_eq_smul_iff f z)

variable (a b : Weight t k) (ha : h.dimension a ≠ 0) (hb : h.dimension b ≠ 0)

/-- Each line of nonzero dimension survives the quotient. -/
abbrev projected : h.AmbientQuotient := h.ambientProjection.obj (h.ribbonLine a ha)

theorem identity_ne_zero : h.ambientCyclicTrace.tr (h.ribbonLine a ha) (𝟙 _) ≠ 0 := by
  intro e
  apply ha
  apply (h.ambientTrace_eq_smul_iff (𝟙 (h.ribbonLine a ha)) 0).mp
  rw [zero_smul]
  exact e

instance simple_projected : Simple (h.projected a ha) :=
  h.ambientCyclicTrace.simple_project (LocallyFinite.finite_length (k := ℂ) (h.ribbonLine a ha))
    (indecomposable_of_simple _) (h.identity_ne_zero a ha)

theorem projected_iso_iff :
    Nonempty (h.projected a ha ≅ h.projected b hb) ↔ a = b :=
  (h.ambientCyclicTrace.project_iso_iff (indecomposable_of_simple (h.ribbonLine a ha))
    (indecomposable_of_simple (h.ribbonLine b hb)) (h.identity_ne_zero a ha)).trans
    (h.ribbonLine_iso_iff a b ha hb)

theorem projected_twist :
    h.projectedRibbon.θ.hom.app (h.projected a ha) = a.twist • 𝟙 (h.projected a ha) := by
  change h.ambientProjection.map (h.ambientRibbon.θ.hom.app (h.ribbonLine a ha)) = _
  rw [h.ribbonLine_twist, Functor.map_smul]
  exact congrArg (a.twist • ·) (h.ambientProjection.map_id _)

theorem projected_dimension :
    (h.projectedRibbon.trace (𝟙 (h.projected a ha))).asHom =
      h.dimension a • 𝟙 (𝟙_ h.AmbientQuotient) := by
  unfold projected
  rw [← h.ambientProjection.map_id]
  exact (h.projected_trace_eq_smul_iff _ _).mpr rfl

theorem projected_hopfLink_iff (z : ℂ) :
    (h.projectedRibbon.trace (doubleBraiding (h.projected a ha) (h.projected b hb)).hom).asHom =
      z • 𝟙 (𝟙_ h.AmbientQuotient) ↔
    (h.pivotal.leftTrace (doubleBraiding (h.line a) (h.line b)).hom).hom.hom.val.hom.hom
      (1 : ℂ) = z :=
  h.projected_trace_eq_smul_iff (doubleBraiding (h.ribbonLine a ha) (h.ribbonLine b hb)).hom z

/-- Any family of labels with nonzero dimensions embeds in the simple classes. -/
def projectedLabels {ι : Type*} (e : ι ↪ Weight t k) (hn : ∀ i, h.dimension (e i) ≠ 0) :
    ι ↪ SimpleClass h.AmbientQuotient where
  toFun i := SimpleClass.of (h.projected (e i) (hn i))
  inj' i j eq := e.injective ((h.projected_iso_iff _ _ (hn i) (hn j)).mp
    (SimpleClass.of_eq_iff.mp eq))

section Minuscule

/-- The minuscule alcove simples survive without a character hypothesis. -/
abbrev projectedMinuscule (hm : a.IsMinuscule) : h.AmbientQuotient :=
  h.projected a (h.minuscule_ne_zero a hm)

theorem projectedMinuscule_twist (hm : a.IsMinuscule) :
    h.projectedRibbon.θ.hom.app (h.projectedMinuscule a hm) = a.twist • 𝟙 (h.projectedMinuscule a hm) :=
  h.projected_twist a _

theorem projectedMinuscule_dimension (hm : a.IsMinuscule) :
    (h.projectedRibbon.trace (𝟙 (h.projectedMinuscule a hm))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ h.AmbientQuotient) := by
  rw [← h.minuscule_dimension a hm]
  exact h.projected_dimension a _

def projectedMinusculeClasses : {a : Weight t k // a.IsMinuscule} ↪ SimpleClass h.AmbientQuotient :=
  h.projectedLabels (Function.Embedding.subtype _) fun i => h.minuscule_ne_zero i.val i.property

end Minuscule

section Alcove
variable (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)

/-- The whole alcove maps to the quotient under the Weyl character identity. -/
abbrev projectedAlcove (x : Weight t k) : h.AmbientQuotient :=
  h.projected x (h.dimension_ne_zero x (hw x))

theorem projectedAlcove_twist (x : Weight t k) :
    h.projectedRibbon.θ.hom.app (h.projectedAlcove hw x) = x.twist • 𝟙 (h.projectedAlcove hw x) :=
  h.projected_twist x _

theorem projectedAlcove_dimension (x : Weight t k) :
    (h.projectedRibbon.trace (𝟙 (h.projectedAlcove hw x))).asHom =
      (x.qdim : ℂ) • 𝟙 (𝟙_ h.AmbientQuotient) := by
  rw [← h.dimension_eq_qdim x (hw x)]
  exact h.projected_dimension x _

def projectedAlcoveClasses : Weight t k ↪ SimpleClass h.AmbientQuotient :=
  h.projectedLabels (Function.Embedding.refl _) fun x => h.dimension_ne_zero x (hw x)

end Alcove

end CatLib.WZW.DynkinType.LongestAction
