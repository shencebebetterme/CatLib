/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:06:12 +08:00
-/
module

public import CatLib.Models.SlTwo.Adjoint
public import CatLib.Modular.Transitive.Row
public import CatLib.Models.SlTwo.TadpoleRecognition

/-! # Ribbon data on the actual even SU(2) fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 320000
variable (k : ℕ)
set_option backward.isDefEq.respectTransparency false

local instance numbered : Fintype (SimpleClass (SU2 k)) := Fintype.ofEquiv _ (labels k)
local notation "R" => RibbonCategory.ribbon (C := SU2 k)

def evenRibbon : RibbonStructure (EvenPart k) := (adjoint k).restrictRibbon R

theorem weight_dim (i : Weight k) : ribbonSimpleDimension R (labels k i) = qdim k i := by
  have a := congrFun (congrFun (sMatrix_eq k) 0) i
  change (R).sMatrix ℂ (labels k 0) (labels k i) = (qdim k i : ℂ) at a
  rw [label_zero,sMatrix_vacuum_over] at a
  exact a

theorem weight_twist (i : Weight k) : twistScalar ℂ R (labels k i) = twist k i := by
  let f : (labels k i).rep ≅ line k i := SimpleClass.repOfIso _
  have n := (R).θ.hom.naturality f.hom
  change f.hom ≫ (R).θ.hom.app (line k i) = (R).θ.hom.app (labels k i).rep ≫ f.hom at n
  erw [twist_line,← twistScalar_smul_id ℂ,Linear.smul_comp,Linear.comp_smul,
    Category.id_comp,Category.comp_id] at n
  have nz : f.hom ≠ 0 := fun z => id_nonzero _ (by simpa [z] using f.hom_inv_id.symm)
  exact smul_left_injective ℂ nz n.symm

theorem even_dim (i : Fin (k/2+1)) :
    ribbonSimpleDimension (evenRibbon k) (evenLabels k i) = qdim k (evenWeight k i) := by
  have d := factor_dim R (adjoint k) (evenLabels k i)
  rw [evenLabels_val,weight_dim] at d
  exact d

theorem even_twist (i : Fin (k/2+1)) :
    twistScalar ℂ (evenRibbon k) (evenLabels k i) = twist k (evenWeight k i) := by
  have d := factor_twist R (adjoint k) (evenLabels k i)
  rw [evenLabels_val,weight_twist] at d
  exact d.symm

def evenAlcove (odd : k % 2 = 1) : Tadpole.Alcove ℂ (k/2) (EvenPart k) where
  label := evenLabels k
  zero := evenLabels_zero k
  rule i j := by
    change categoryTable ℂ (evenLabels k) i (Fin.last _) j = _
    rw [even_categoryTable,Tadpole.even_top odd]

end CatLib.Transitive
