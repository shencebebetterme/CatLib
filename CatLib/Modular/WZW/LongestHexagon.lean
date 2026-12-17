/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:22:52 +08:00
-/
module

public import CatLib.Modular.WZW.HighestHexagon
public import CatLib.Modular.WZW.LongestCactus
public import CatLib.Modular.WZW.LongestUnit
public import CatLib.TensorCategory.CactusTensor

/-! # The braided subcategory containing all alcove modules

The longest-word map is a normalized crossing with coherent reversal
of triples. Its hexagon on a cyclic highest vector puts each alcove
module in the full braided tensor subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

theorem reverse_triple (X Y Z : t.TypeOneModules k) :
    (h.crossing (X ⊗ Y) Z).hom ≫ Z ◁ (h.crossing X Y).hom =
      (α_ X Y Z).hom ≫ (h.crossing X (Y ⊗ Z)).hom ≫ (h.crossing Y Z).hom ▷ X ≫ (α_ Z Y X).hom := by
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  apply WeightModule.hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext (longestLinear_cactus X Y Z)

/-- The crossing corrected by the Cartan phase. -/
def cactus : Cactus (t.TypeOneModules k) where
  σ := h.crossing
  naturality_left f Z := h.natural _ Z f (𝟙 Z)
  naturality_right X _ _ f := h.natural X _ (𝟙 X) f
  unit := h.unit
  cactus := h.reverse_triple

/-- The two braiding hexagons hold on the alcove-generated sector. -/
theorem good (a : Weight t k) : h.cactus.good a.integrableModule :=
  fun Y Z => h.hexagon a.integrableModule Y Z a a.alcoveVector_highest a.alcoveVector_cyclic

end CatLib.WZW.DynkinType.LongestAction
