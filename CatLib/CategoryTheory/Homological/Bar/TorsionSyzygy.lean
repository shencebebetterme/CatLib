/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:08:30 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.SquareZeroAlgebra
public import CatLib.CategoryTheory.Homological.Bar.RegularEnvelope
public import CatLib.CategoryTheory.Homological.Bar.Torsion
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The relative presentation of the integral square-zero algebra

Multiplication from the free rank-one enveloping module splits over
the integers. Its kernel is annihilated by two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping.SquareZero
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
open TrivSqZeroExt

abbrev source := regular ℤ A
abbrev free := ModuleCat.of R R
abbrev forget := ScalarExtension.ground ℤ R

/-- The action of the enveloping algebra evaluated at the unit. -/
def mult : free ⟶ source :=
  ModuleCat.ofHom (X := free) (Y := source) (LinearMap.toSpanSingleton R source (show source from (1 : A)))

theorem mult_apply (r : R) : mult.hom r = (show source from product r) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    have e := regular_tmul ℤ A a b.unop 1
    rw [one_mul] at e
    exact e
  | add a b ha hb => rw [map_add, map_add, ha, hb]

abbrev syzygy := ModuleCat.of R mult.hom.ker
def inclusion : syzygy ⟶ free := ModuleCat.ofHom mult.hom.ker.subtype

theorem syzygy_killed : (2 : ℤ) • 𝟙 syzygy = 0 := by
  ext y
  have h : product y.val = 0 := (mult_apply _).symm.trans y.property
  exact killed _ h

def split : forget.obj source ⟶ forget.obj free :=
  ModuleCat.ofHom (X := forget.obj source) (Y := forget.obj free)
    { toFun := fun a => firstSlot (show A from a)
      map_add' := map_add firstSlot
      map_smul' := by
        intro r a
        refine (congrArg (fun z : forget.obj source => firstSlot (show A from z))
          (int_smul_eq_zsmul (forget.obj source).isModule r a)).trans ?_
        exact (map_zsmul firstSlot r (show A from a)).trans
          (int_smul_eq_zsmul (forget.obj free).isModule r (firstSlot a)).symm }

theorem split_mult : split ≫ forget.map mult = 𝟙 _ := by
  ext y
  exact (mult_apply (firstSlot y)).trans (mul_one (show A from y))

theorem presentation : AllowableExact forget inclusion mult where
  zero := by ext y; exact y.property
  exact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      exact Submodule.range_subtype _
    · exact (ModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
    · apply (ModuleCat.epi_iff_surjective _).mpr
      intro y
      exact ⟨firstSlot y, (mult_apply (firstSlot y)).trans (mul_one (show A from y))⟩
  split := IsSplitEpi.mk' ⟨split, split_mult⟩

theorem free_projective : Projective free :=
  @ModuleCat.projective_of_categoryTheory_projective _ _ _ (inferInstanceAs (Module.Projective R R))

end CatLib.Enveloping.SquareZero
