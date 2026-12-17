/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:12:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwoSidedOrbit

/-! # Two-sided local divisibility, Corollary 10.7 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwoSided
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter DeligneTensorProduct InternalHochschild Local
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
  ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 4096

open scoped CatLib.Frobenius.TwoSided
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local notation "Q" => FusionProduct ℂ C Cᴹᵒᵖ

local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

open Linking TwoCategory TwoCategory.ModCat External
variable [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)
local notation "allC" => (⊤ : ClosedSimpleClasses ℂ C)

/-- Keep the use of global Frobenius divisibility confined to the second assertion. -/
theorem two_divisibilities (X : C) [Simple X] :
    IsIntegral ℤ ((allC).categoricalDim * categoricalMass (doubleCoset D E X) /
      (D.categoricalDim * E.categoricalDim)) ∧
    ((∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T) → ∀ i ∈ doubleCoset D E X, IsIntegral ℤ
      (D.categoricalDim * E.categoricalDim * categoricalMass (doubleCoset D E X) /
        squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i))) := by
  let := SimpleClass.fintype ℂ Q
  let N := ModCat.of ℂ Q C ss
  let : Nonempty I := ⟨SimpleClass.of X⟩
  let : SimpleObject N := Linking.simple (irreducible C) ss
  let a := fun Y => ModuleInternalHom.fusionWitness (C := Q) ℂ X Y
  obtain ⟨R⟩ := Induction.exists_induction (N := N) (J := X) (product D E) a
  let L := R.link.tgt
  have h : L.componentMass (product D E) X = categoricalMass (doubleCoset D E X) * (allC).categoricalDim :=
    component_norm D E L X
  have eq := product_dim D E
  constructor
  · obtain ⟨_,m,_,z,_⟩ := R.proposition10_3 (a X)
    rw [← m,h,eq,mul_comm (categoricalMass _)] at z
    exact z
  intro div i hi
  obtain ⟨Y,r⟩ := R.lift_simple (a X) i.rep ((orbit_iff D E X i).mpr hi)
  have z := R.equation10_6 (a X) r
  obtain ⟨s,hy,_⟩ := r
  let b := ModuleInternalHom.fusionWitness (C := Q) ℂ Y Y
  have t := R.link.src.local_divides (product D E) div b (R.lift_end Y b hy)
  rw [← z,h,eq,translate_norm L i,unit_norm L,← mul_assoc,
    mul_div_mul_right _ _ (nonzero (allC))] at t
  exact t

end CatLib.Frobenius.TwoSided

namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory FusionCenter TwoSided External
open scoped Classical
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (D E : ClosedSimpleClasses ℂ C)

theorem corollary10_7_mass (X : C) [Simple X] :
    IsIntegral ℤ ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim * categoricalMass (doubleCoset D E X) /
      (D.categoricalDim * E.categoricalDim)) :=
  (two_divisibilities D E X).1

theorem corollary10_7_simple (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T],
    Divisibility T) (X : C) [Simple X] (i : SimpleClass C) (hi : i ∈ doubleCoset D E X) :
    IsIntegral ℤ (D.categoricalDim * E.categoricalDim * categoricalMass (doubleCoset D E X) /
        squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)) :=
  (two_divisibilities D E X).2 global i hi

theorem corollary10_7_simple_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary)
    (X : C) [Simple X] (i : SimpleClass C) (hi : i ∈ doubleCoset D E X) :
    IsIntegral ℤ (D.categoricalDim * E.categoricalDim * categoricalMass (doubleCoset D E X) /
        squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)) :=
  corollary10_7_simple D E (Palcoux.divisibility_of_references eg pure sec inj) X i hi

end CatLib.Frobenius.Local
