/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:41:04 +08:00
-/
import CatLib.Modular.WZW.RibbonAmbient

/-! # Ribbon ambient categories and highest weight labels -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

section
variable (t : DynkinType) (k : ℕ) [BraidedCategory (t.WeightModules k)]

example : TensorCategory ℂ (t.RibbonAmbient k) := t.ambientTensorCategory k
example : RibbonCategory (t.RibbonAmbient k) := t.ambientRibbonCategory k
example : LocallyFinite ℂ (t.RibbonAmbient k) := inferInstance

example (X : t.RibbonAmbient k) (f : X ⟶ X) :
    ((t.ambientRibbon k).trace f).asHom.hom = (t.weightPivotal k).leftTrace f.hom :=
  t.ambientTrace k f

example (a : Weight t k) (h : a.IsMinuscule) : Simple (a.minusculeRibbon h) :=
  inferInstance

example (a : Weight t k) (h : a.IsMinuscule) :
    ((t.ambientRibbon k).trace (𝟙 (a.minusculeRibbon h))).asHom.hom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) :=
  a.minusculeRibbon_dimension h

example (a : Weight t k) (h : a.IsMinuscule) :
    ((t.ambientRibbon k).trace (𝟙 (a.minusculeRibbon h))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (t.RibbonAmbient k)) := by
  apply (t.ambientScalar_eq_iff k _ _).mp
  rw [t.ambientScalar_apply]
  exact a.minusculeRibbon_dimension h

end

variable (k : ℕ)
example : Weight (.A 1) k ↪ SimpleClass (DynkinType.RibbonAmbientA1 k) :=
  Weight.alcoveRibbonClassesA1 k

example (a : Weight (.A 1) k) : Simple a.alcoveRibbonA1 := inferInstance

example (a : Weight (.A 1) k) :
    ((DynkinType.ambientRibbonA1 k).trace (𝟙 a.alcoveRibbonA1)).asHom.hom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) :=
  a.alcoveRibbonA1_dimension

#print axioms DynkinType.ambientRibbon
#print axioms DynkinType.generated_le_ambient
#print axioms Weight.minusculeRibbon_dimension
#print axioms DynkinType.ambientRibbonA1
#print axioms Weight.alcoveRibbonClassesA1
#print axioms Weight.alcoveRibbonA1_dimension
