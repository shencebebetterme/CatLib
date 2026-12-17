/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:33:58 +08:00
-/
import CatLib.Modular.WZW.LongestProjection

/-! # Alcove simples in the quotient for the longest crossing -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k) (a b : Weight t k)

example : RibbonCategory h.RibbonAmbient := h.ambientRibbonCategory
example : RibbonCategory h.AmbientQuotient := h.projectedRibbonCategory
example : TensorCategory ℂ h.AmbientQuotient := h.projectedTensorCategory
example (ha : a.IsMinuscule) : Simple (h.projectedMinuscule a ha) := inferInstance

example (ha : a.IsMinuscule) :
    (h.projectedRibbon.trace (𝟙 (h.projectedMinuscule a ha))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ h.AmbientQuotient) := h.projectedMinuscule_dimension a ha

example (ha : h.dimension a ≠ 0) (hb : h.dimension b ≠ 0)
    (e : h.projected a ha ≅ h.projected b hb) : a = b :=
  (h.projected_iso_iff a b ha hb).mp ⟨e⟩

variable (hw : ∀ x : Weight t k, x.HasAlcoveCharacter)

example : h.projectedAlcoveClasses hw a = SimpleClass.of (h.projectedAlcove hw a) := rfl
example : h.projectedRibbon.θ.hom.app (h.projectedAlcove hw a) =
    a.twist • 𝟙 (h.projectedAlcove hw a) := h.projectedAlcove_twist hw a

#print axioms Weight.hasAlcoveCharacter_of_minuscule
#print axioms DynkinType.LongestAction.generated_le_ambient
#print axioms DynkinType.LongestAction.ribbonLabels
#print axioms DynkinType.LongestAction.projected_semisimple
#print axioms DynkinType.LongestAction.projected_hopfLink_iff
#print axioms DynkinType.LongestAction.projectedLabels
#print axioms DynkinType.LongestAction.projectedMinuscule_dimension
#print axioms DynkinType.LongestAction.projectedMinuscule_twist
#print axioms DynkinType.LongestAction.projectedAlcoveClasses
#print axioms DynkinType.LongestAction.projectedAlcove_twist
