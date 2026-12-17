/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:28:04 +08:00
-/
import CatLib.Modular.WZW.LongestTwist

/-! # The longest crossing on the braided subcategory -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k) (a b : Weight t k)

example : BraidedCategory h.Modules := inferInstance
example : TensorCategory ℂ h.Modules := h.tensorCategory
example : SphericalCategory h.Modules := h.sphericalCategory
example : Simple (h.line a) := inferInstance
example (e : h.line a ≅ h.line b) : a = b := (h.line_iso_iff a b).mp ⟨e⟩

example (f : h.line a ⊗ h.line b ⟶ h.line a ⊗ h.line b) :
    (h.pivotal.leftTrace f).hom.hom = (t.weightPivotal k).leftTrace f.hom.hom :=
  h.trace f

example : h.balancing.θ.hom.app (h.line a) = a.twist • 𝟙 (h.line a) :=
  h.line_twist a

#print axioms IsTensorSubcategory.pivotal_component
#print axioms Cactus.pivotal_component
#print axioms DynkinType.LongestAction.traceSpherical
#print axioms DynkinType.LongestAction.trace_basis
#print axioms DynkinType.LongestAction.dim_eq_qdim
#print axioms DynkinType.LongestAction.labels
#print axioms DynkinType.LongestAction.line_twist
