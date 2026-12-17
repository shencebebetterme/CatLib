/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:15:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommonProjection
public import CatLib.FusionCategory.Frobenius.CosetStabilizer
public import CatLib.FusionCategory.Frobenius.TwoSidedDivisibility
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber

/-! # The two intersection formulas in Corollary 10.7 -/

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
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ
local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

open Linking TwoCategory TwoCategory.ModCat

private theorem cancel_mass {K : Type*} [Field K] {a b c t z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    (e : z * t / (a*b) = a * t / (a*c)) : z/a = b/c := by
  field_simp at e ⊢
  exact e

variable [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)
    (X : C) [Simple X] (h : D.property (X ⊗ (Xᘁ : C)))

theorem comparison :
    let H := intersection D E X h
    categoricalMass (doubleCoset D E X) / D.categoricalDim = E.categoricalDim / H.categoricalDim ∧
    fpMass (doubleCoset D E X) / D.fpDim = E.fpDim / H.fpDim := by
  let H := intersection D E X h
  let := SimpleClass.fintype ℂ Q
  let N := ModCat.of ℂ Q C ss
  let : Nonempty I := ⟨SimpleClass.of X⟩
  let : SimpleObject N := Linking.simple (irreducible C) ss
  let a := fun Y => ModuleInternalHom.fusionWitness (C := Q) ℂ X Y
  obtain ⟨R⟩ := Induction.exists_induction (N := N) (J := X) (product D E) a
  let L := R.link.tgt
  obtain ⟨d,⟨hd,nd⟩,_⟩ := existsUnique_moduleFPDimension ℂ (irreducible C) ss
  obtain ⟨c,f⟩ := common_factor (N := N) (irreducible C) hd nd (a X) R
    (product_le D E X h) (end_supported D E X h (a X))
  have eq := one_sided D X h
  have sub : doubleCoset D H X = component D X := smaller_coset D E X h
  change L.componentMass (product D E) X / _ = L.componentMass (product D H) X / _ at c
  rw [component_norm D E L,component_norm D H L,product_dim D E,product_dim D H,sub,eq.1] at c
  change normalizedMass (product D E) ss d X = normalizedMass (product D H) ss d X at f
  rw [fp_component D E X hd,fp_component D H X hd,sub,eq.2] at f
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have p : 0 < d (𝟙_ C) := simple_pos hd (ss _)
  exact ⟨cancel_mass (nonzero D) (nonzero E) (nonzero H) (nonzero _) c,
    cancel_mass D.fpDim_pos.ne' E.fpDim_pos.ne' H.fpDim_pos.ne' (pow_ne_zero _ p.ne') f⟩

end CatLib.Frobenius.TwoSided

namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory FusionCenter TwoSided
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (D E : ClosedSimpleClasses ℂ C) (X : C) [Simple X]

/-- The intersection is constructed from the double coset data.
Its simple and nonsimple objects are characterized by summands of X* U X. -/
theorem corollary10_7_intersection (h : D.property (X ⊗ (Xᘁ : C))) :
    ∃ DX : ClosedSimpleClasses ℂ C,
      (∀ Y, DX.property Y ↔ ∃ U, D.property U ∧ Nonempty (Retract Y ((Xᘁ : C) ⊗ U ⊗ X))) ∧
      categoricalMass (doubleCoset D E X) / D.categoricalDim =
        E.categoricalDim / (DX ⊓ E).categoricalDim ∧
      fpMass (doubleCoset D E X) / D.fpDim = E.fpDim / (DX ⊓ E).fpDim :=
  ⟨conjugate D X h,conjugate_iff D X h,comparison D E X h⟩

/-- The two d-numbers immediately following Corollary 10.7. -/
theorem corollary10_7_dNumber (h : D.property (X ⊗ (Xᘁ : C))) :
    IsDNumber (categoricalMass (doubleCoset D E X) / D.categoricalDim) ∧
    IsDNumber ((fpMass (doubleCoset D E X) / D.fpDim : ℝ) : ℂ) := by
  obtain ⟨DX,_,cat,fp⟩ := corollary10_7_intersection D E X h
  obtain ⟨i,j,_⟩ := corollary10_6 D E X D (.inl rfl)
  have dn (S : ClosedSimpleClasses ℂ C) : IsDNumber S.categoricalDim ∧ IsDNumber (S.fpDim : ℂ) := by
    let := SimpleClass.fintype ℂ S.Category
    rw [S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact ⟨IntrinsicSphericalization.intrinsicDimension_isDNumber _,
      IntrinsicSphericalization.globalFPDim_isDNumber (C := S.Category)⟩
  rw [cat] at i
  rw [fp] at j
  rw [cat,fp,Complex.ofReal_div]
  have integral : IsIntegral ℤ ((E.fpDim / (DX ⊓ E).fpDim : ℝ) : ℂ) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr j
  rw [Complex.ofReal_div] at integral
  exact ⟨(dn E).1.div (dn _).1 i,(dn E).2.div (dn _).2 integral⟩

end CatLib.Frobenius.Local
