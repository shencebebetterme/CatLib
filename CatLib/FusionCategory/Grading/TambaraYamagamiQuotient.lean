/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:48:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiAction
public import CatLib.FusionCategory.Grading.TambaraYamagamiParity

/-! # Modularization of nonsymmetric braided Tambara–Yamagami categories -/

@[expose] public section
noncomputable section
namespace CatLib.HasTambaraYamagamiRules
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open FusionCenter ClosedSimpleClasses
open Deequivariantization TambaraYamagami
universe v
section
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {C : Type v} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] (h : HasTambaraYamagamiRules C)
local notation "L" => SimpleClass C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses k C).centralizer
variable (ns : ¬ ∀ X Y : C, Centralizes X Y)
set_option backward.isDefEq.respectTransparency false

include h

omit [CharZero k] in
theorem center_dimension_of_transparency
    (test : ∀ j : SimpleClass C, (∀ Y, Centralizes j.rep Y) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _)
    (alt : ∀ j : L, IsTensorInvertible j.rep → (β_ j.rep j.rep).hom = 𝟙 _) :
    fusionGlobalFPDim (C := C) k = 2 * (Z).fpDim := by
  have m (j : L) : (Z).mem j ↔ (invertibles k C).mem j := by
    rw [← (Z).simple_rep,centralizer,centralizerClasses_property,property_top]
    change (∀ Y, True → Centralizes j.rep Y) ↔ IsTensorInvertible j.rep
    simp only [true_implies,test j]
    exact ⟨And.left,fun v => ⟨v,alt j v⟩⟩
  have e : (Z) = invertibles k C := le_antisymm (fun j => (m j).mp) (fun j => (m j).mpr)
  rw [e]
  exact h.global_eq_twice_pointed k

include ns in
/-- The dimension, action and recovery statements of the modularization
given the intrinsic description of transparent simples. -/
theorem modularization_of_transparency
    (test : ∀ j : SimpleClass C, (∀ Y, Centralizes j.rep Y) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (D : Type v) (_ : CategoryTheory.Category.{0} D) (_ : BraidedFusionCategory k D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k) (_ : J.Faithful),
      IsMugerNondegenerate D ∧ IsDominant J ∧ Recovered k G J ∧
      (IsMulCommutative G ∧ Nonempty (G ≃* (Units.map (Skeleton.monoidHom J)).ker)) ∧
      (∀ j : L, IsSumOfTensorUnits (J.obj j.rep) ↔ IsTensorInvertible j.rep ∧
        (β_ j.rep j.rep).hom = 𝟙 _) ∧ (Nat.card G : ℝ) = (Z).fpDim ∧
      fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k / Nat.card G ∧
      ((∀ j : L, IsTensorInvertible j.rep → (β_ j.rep j.rep).hom = 𝟙 _) →
        fusionGlobalFPDim (C := D) k = 2 ∧ IsPointedTensorCategory (C := D)) ∧
      (IsIntegralFusion (C := C) k ↔ IsPointedTensorCategory (C := D)) ∧
      (¬ IsIntegralFusion (C := C) k → fusionGlobalFPDim (C := D) k = 4 ∧
        ¬ IsPointedTensorCategory (C := D)) := by
  obtain ⟨G,gr,fg,D,d,b,J,br,a,l,f,nd,dom,recov,⟨F,bf,af,lf,ff,if',c,t⟩,_,n,dim⟩ :=
    modularize (h.tannakian_center_over k ns)
  refine ⟨G,gr,fg,D,d,b,J,br,a,l,f,nd,dom,recov,h.acting_group ns J dom nd F c t,
    fun j => (kernel_iff_transparent (k := k) J dom nd j.rep).trans (test j),n,dim,?_,
    h.integral_iff_pointed k J dom nd,h.ising_of_not_integral k J dom nd⟩
  · intro alt
    have two : fusionGlobalFPDim (C := D) k = 2 := by
      rw [dim,h.center_dimension_of_transparency k test alt,← n,
        mul_div_cancel_right₀ _ (by exact_mod_cast Nat.card_pos.ne')]
    refine ⟨two,?_⟩
    by_contra np
    have ni := mt (h.integral_iff_pointed k J dom nd).mp np
    have four := (h.ising_of_not_integral k J dom nd ni).1
    linarith

end

section
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] (h : HasTambaraYamagamiRules C)
local notation "L" => SimpleClass C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses k C).centralizer
variable (ns : ¬ ∀ X Y : C, Centralizes X Y)
set_option backward.isDefEq.respectTransparency false

include h ns

/-- Natale 6.2, nondegenerate case. -/
theorem nontrivial_self_braiding_over (nd : IsMugerNondegenerate C) (j : L)
    (inv : IsTensorInvertible j.rep) (ne : j ≠ fusionUnitClass k) :
    (β_ j.rep j.rep).hom ≠ 𝟙 _ := by
  intro eq
  apply ne
  apply unitClass_of_isSumOfTensorUnits k
  rw [← nd]
  exact fun Y _ => (h.transparent_iff_self_braiding_over k ns j).mpr ⟨inv,eq⟩ Y

/-- Natale 6.1, 6.3 and 6.5. The nonsymmetric category admits a
modularization by a braided group action, with an explicit Ising model
for the quotient in the nonintegral case. -/
theorem exists_modularization_over :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (D : Type 1) (_ : CategoryTheory.Category.{0} D) (_ : BraidedFusionCategory k D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k) (_ : J.Faithful),
      IsMugerNondegenerate D ∧ IsDominant J ∧ Recovered k G J ∧
      (IsMulCommutative G ∧ Nonempty (G ≃* (Units.map (Skeleton.monoidHom J)).ker)) ∧
      (∀ j : L, IsSumOfTensorUnits (J.obj j.rep) ↔ IsTensorInvertible j.rep ∧
        (β_ j.rep j.rep).hom = 𝟙 _) ∧ (Nat.card G : ℝ) = (Z).fpDim ∧
      fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k / Nat.card G ∧
      ((∀ j : L, IsTensorInvertible j.rep → (β_ j.rep j.rep).hom = 𝟙 _) →
        fusionGlobalFPDim (C := D) k = 2 ∧ IsPointedTensorCategory (C := D)) ∧
      (IsIntegralFusion (C := C) k ↔ IsPointedTensorCategory (C := D)) ∧
      (¬ IsIntegralFusion (C := C) k → ∃ (q : k) (hq : IsPrimitiveRoot q 8)
        (_b : BraidedCategory (TambaraYamagami.Category (isingPairing k) (isingTau q hq))),
        Nonempty (LinearBraidedEquivalence k
          (TambaraYamagami.Category (isingPairing k) (isingTau q hq)) D)) := by
  obtain ⟨G,gr,fg,D,d,b,J,br,a,l,f,nd,dom,recov,group,labels,n,dim,two,pt,ni⟩ :=
    h.modularization_of_transparency k ns (h.transparent_iff_self_braiding_over k ns)
  refine ⟨G,gr,fg,D,d,b,J,br,a,l,f,nd,dom,recov,group,labels,n,dim,two,pt,?_⟩
  intro non
  obtain ⟨d4,np⟩ := ni non
  exact FusionGrading.braidedIsing_of_four_nonpointed_over k d4 np

end

variable {C : Type v} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (h : HasTambaraYamagamiRules C)
local notation "L" => SimpleClass C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses ℂ C).centralizer
variable (ns : ¬ ∀ X Y : C, Centralizes X Y)
set_option backward.isDefEq.respectTransparency false

include h ns

theorem kernel_labels {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    (J : C ⥤ D) [J.Braided] [J.Additive] (dom : IsDominant J) (nd : IsMugerNondegenerate D)
    (j : L) :
    IsSumOfTensorUnits (J.obj j.rep) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _ :=
  (kernel_iff_transparent J dom nd _).trans (h.transparent_iff_self_braiding ns j)

theorem center_dimension_of_alternating
    (alt : ∀ j : L, IsTensorInvertible j.rep → (β_ j.rep j.rep).hom = 𝟙 _) :
    fusionGlobalFPDim (C := C) ℂ = 2 * (Z).fpDim := by
  exact h.center_dimension_of_transparency ℂ (h.transparent_iff_self_braiding ns) alt

/-- Natale 6.2, nondegenerate case. -/
theorem nontrivial_self_braiding (nd : IsMugerNondegenerate C) (j : L)
    (inv : IsTensorInvertible j.rep) (ne : j ≠ fusionUnitClass ℂ) :
    (β_ j.rep j.rep).hom ≠ 𝟙 _ := by
  intro eq
  apply ne
  apply unitClass_of_isSumOfTensorUnits ℂ
  rw [← nd]
  exact fun Y _ => (h.transparent_iff_self_braiding ns j).mpr ⟨inv,eq⟩ Y

/-- Natale 6.1, 6.3 and 6.5. The nonsymmetric category admits a
modularization by a braided group action, with an explicit Ising model
for the quotient in the nonintegral case. -/
theorem exists_modularization :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (D : Type v) (_ : CategoryTheory.Category.{0} D) (_ : BraidedFusionCategory ℂ D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ) (_ : J.Faithful),
      IsMugerNondegenerate D ∧ IsDominant J ∧ Recovered ℂ G J ∧
      (IsMulCommutative G ∧ Nonempty (G ≃* (Units.map (Skeleton.monoidHom J)).ker)) ∧
      (∀ j : L, IsSumOfTensorUnits (J.obj j.rep) ↔ IsTensorInvertible j.rep ∧
        (β_ j.rep j.rep).hom = 𝟙 _) ∧ (Nat.card G : ℝ) = (Z).fpDim ∧
      fusionGlobalFPDim (C := D) ℂ = fusionGlobalFPDim (C := C) ℂ / Nat.card G ∧
      ((∀ j : L, IsTensorInvertible j.rep → (β_ j.rep j.rep).hom = 𝟙 _) →
        fusionGlobalFPDim (C := D) ℂ = 2 ∧ IsPointedTensorCategory (C := D)) ∧
      (IsIntegralFusion (C := C) ℂ ↔ IsPointedTensorCategory (C := D)) ∧
      (¬ IsIntegralFusion (C := C) ℂ → ∃ (ε : ℤˣ)
        (_b : BraidedCategory (TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε))),
        Nonempty (LinearBraidedEquivalence ℂ
          (TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)) D)) := by
  obtain ⟨G,gr,fg,D,d,b,J,br,a,l,f,nd,dom,recov,group,labels,n,dim,two,pt,ni⟩ :=
    h.modularization_of_transparency ℂ ns (h.transparent_iff_self_braiding ns)
  refine ⟨G,gr,fg,D,d,b,J,br,a,l,f,nd,dom,recov,group,labels,n,dim,two,pt,?_⟩
  intro non
  obtain ⟨d4,np⟩ := ni non
  exact FusionGrading.braidedIsing_of_four_nonpointed d4 np

end CatLib.HasTambaraYamagamiRules
