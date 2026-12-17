/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:49 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Positive
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Unitary.Modular

/-! # Uniqueness of the positive ribbon

Galindo, *On braided and ribbon unitary fusion categories*, Proposition 3.4
and the uniqueness assertion of Theorem 3.5. The comparison uses positivity
of the simple dimensions and works before fixing dagger solutions.
-/

@[expose] public section
namespace CatLib
open CategoryTheory FusionCenter
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A complex braided fusion category is pseudo-unitary exactly when it admits
a unique ribbon with `dim i = FPdim i` on simple representatives. -/
theorem pseudoUnitary_iff_existsUnique_positiveRibbon :
    IsPseudoUnitary C ↔ ∃! r : RibbonStructure C, PositiveRibbon r := by
  rw [pseudoUnitary_iff_positiveRibbon]
  refine ⟨fun ⟨r,hr⟩ => ⟨r,hr,fun s hs => ?_⟩, ExistsUnique.exists⟩
  exact RibbonStructure.ext_twist (hs.unique_twist hr)

variable [DaggerCategory C] {r s : RibbonStructure C}

/-- A unitary ribbon has the canonical simple dimensions `dim i = FPdim i`. -/
theorem IsUnitaryRibbon.positive (h : IsUnitaryRibbon r) : PositiveRibbon r :=
  (positiveRibbon_iff r).mpr fun i => by
    rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
    exact h.dimension_positive i.rep

/-- Galindo's uniqueness assertion on a fixed braided fusion category:
two unitary ribbon structures coincide, including their twists on nonsimple objects. -/
theorem IsUnitaryRibbon.unique (hr : IsUnitaryRibbon r) (hs : IsUnitaryRibbon s) : r = s :=
  RibbonStructure.ext_twist (hr.positive.unique_twist hs.positive)

end CatLib
