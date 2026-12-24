/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:32:51 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Diagonal

/-! # The unit is an isometry and the cup has explicit entries

Between simple objects the kernel is symmetric under adjoints.
This computes the ordinary norm of the algebra unit and the cup
obtained by comultiplying that unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

theorem simpleUnit (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ

attribute [local instance] simpleUnit

theorem kernel_symmetry (S T : C) [Simple S] [Simple T] :
    dagger (kernel S T) = kernel T S := by
  by_cases h : Nonempty (S ≅ T)
  · let e := phase h.some
    have u : IsUnitaryIso e := phase_unitary _
    rw [kernel_of_unitary e u,kernel_of_unitary e.symm u.symm,paired_dagger,u]
    rfl
  rw [kernel_of_disjoint h,kernel_of_disjoint (show ¬Nonempty (T ≅ S) from
    fun v => h ⟨v.some.symm⟩)]
  exact map_zero (daggerMap (line S) (line T))

variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)
local notation "A" => diagonal R

theorem unit_isometry : dagger (counit R) ≫ counit R = 𝟙 _ := by
  funext i j
  cases i
  cases j
  rw [Mat_.id_apply_self]
  change (∑ a, dagger (kernel (R a).rep (𝟙_ C)) ≫ kernel (R a).rep (𝟙_ C)) = 𝟙 (line (𝟙_ C))
  simp only [kernel_symmetry,kernel_chain R (𝟙_ C),kernel_of_unitary (Iso.refl (𝟙_ C))
    (DaggerCategory.dagger_id _),Iso.refl_hom,paired_id]

def cupEntry (X Y : C) : 𝟙_ (Pairs C) ⟶ line X ⊗ line Y :=
  (rootDim X * rootDim Y) • kernel (𝟙_ C) (X ⊗ Y)

theorem unit_split (T X Y : C) [Simple T] :
    kernel (𝟙_ C) T ≫ split T X Y =
      (rootDim X * rootDim Y) • (kernel (𝟙_ C) T ≫ kernel T (X ⊗ Y)) := by
  by_cases h : Nonempty (T ≅ 𝟙_ C)
  · rw [split,weight,root_iso h.some,root_unit,div_one,Linear.comp_smul]
  rw [kernel_of_disjoint (show ¬Nonempty (𝟙_ C ≅ T) from fun p => h ⟨p.some.symm⟩),
    zero_comp,zero_comp,smul_zero]

theorem cup_entry (i j : I) :
    (dagger (counit R) ≫ delta R) PUnit.unit (i,j) = cupEntry (R i).rep (R j).rep := by
  change (∑ a, dagger (kernel (R a).rep (𝟙_ C)) ≫ split (R a).rep (R i).rep (R j).rep) = _
  simp only [kernel_symmetry,unit_split,← smul_sum,kernel_chain R (𝟙_ C),cupEntry]

end CatLib.LongoRehren
