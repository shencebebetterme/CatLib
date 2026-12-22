/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:52:00 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenPair
public import CatLib.FusionCategory.SmallGlobal.Dihedral

/-! # The mixed Fibonacci product with a pointed factor of order two -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical goldenRatio IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "R" => Real.sqrt 5
local notation "A" => ((5 + Real.sqrt 5)/2)

attribute [local instance] ClosedSimpleClasses.ExactFactorization.subBraided

local instance subLabels (S : ClosedSimpleClasses ℂ C) : Fintype (SimpleClass S.Category) :=
  SimpleClass.fintype ℂ _

open Fibonacci hiding Category

def OppositeForms {D : Type 1} [Category.{0} D] [FusionCategory ℂ D]
    (p : PivotalStructure C) (q : PivotalStructure D) : Prop :=
  (PivotallyEquivalent ℂ p pivot ∧ IsConjugate q) ∨
    (PivotallyEquivalent ℂ q pivot ∧ IsConjugate p)

/-- The two product equivalences use the braidings inherited by the
factors. The two distinguished spherical structures are opposite forms. -/
structure MixedTen (p : PivotalStructure C) where
  first : ClosedSimpleClasses ℂ C
  second : ClosedSimpleClasses ℂ first.centralizer.Category
  left : GoldenFactor first
  right : GoldenFactor second
  forms : OppositeForms (p.restrict first.property.ι)
    ((p.restrict first.centralizer.property.ι).restrict second.property.ι)
  pointed : IsPointedTensorCategory (C := second.centralizer.Category)
  size : second.centralizer.fpDim = 2

namespace MixedTen
variable {p : PivotalStructure C} (h : MixedTen p)

theorem decomposition :
    Nonempty (LinearBraidedEquivalence ℂ
      (FusionProduct ℂ h.first.Category h.first.centralizer.Category) C) ∧
    Nonempty (LinearBraidedEquivalence ℂ
      (FusionProduct ℂ h.second.Category h.second.centralizer.Category)
      h.first.centralizer.Category) :=
  ⟨h.left.product,h.right.product⟩

theorem modular : IsMugerNondegenerate h.second.centralizer.Category ↔ IsMugerNondegenerate C :=
  (h.second.nondegenerate_centralizer_iff h.right.nd).trans
    (h.first.nondegenerate_centralizer_iff h.left.nd)

include h in
theorem perron : fusionGlobalFPDim (C := C) ℂ = 15+5*R := by
  rw [← h.first.fpDim_mul_centralizer_of_nondegenerate h.left.nd,h.left.size]
  change A * fusionGlobalFPDim (C := h.first.centralizer.Category) ℂ = _
  rw [← h.second.fpDim_mul_centralizer_of_nondegenerate h.right.nd,h.right.size,h.size]
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)/2

end MixedTen

variable (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ))
include hs dim

theorem ten_mixed (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) : Nonempty (MixedTen P) := by
  obtain ⟨S,h,T,t,val,pt,card⟩ := ten_pair P hs dim nw
  let a := P.restrict S.property.ι
  let q := P.restrict S.centralizer.property.ι
  let b := q.restrict T.property.ι
  let c := q.restrict T.centralizer.property.ι
  have m : mass P = 10 := (intrinsic_eq_spherical _ P hs).trans dim
  have x : mass P = mass a * mass q := h.exact.categoricalDim_mul P _ _ _
  have y : mass q = mass b * mass c := t.exact.categoricalDim_mul q _ _ _
  have z : mass c = 2 := by
    let := FusionCategory.simpleUnit (k := ℂ) (C := T.centralizer.Category)
    unfold mass
    rw [categoricalDimOfIso_of_pointed pt,← Nat.card_congr (simpleClassEquivTensorUnits pt),
      card,Nat.cast_ofNat]
  rw [x,y,z,← mul_assoc] at m
  exact ⟨⟨S,T,h,t,opposite_forms (h.form a) (t.form b) (by linear_combination m/2),pt,val⟩⟩

/-- Yu, Corollary 4.13. The non-weakly-integral case always splits,
including when there is a transparent boson. -/
theorem premodular_ten :
    IsPointedTensorCategory (C := C) ∨ Nonempty (MixedTen P) ∨
      ∃ E : C ≌ FDRep ℂ (DihedralGroup 5),
        E.functor.Linear ℂ ∧ E.functor.Additive ∧ Nonempty E.functor.Monoidal := by
  by_cases hw : IsWeaklyIntegralFusion (C := C) ℂ
  · have val : fusionGlobalFPDim (C := C) ℂ = ((2*5 : ℕ):ℝ) := by
      apply Complex.ofReal_injective
      rw [weak_eq P hs hw,dim]
      norm_num
    exact or_iff_not_imp_left.mpr fun np => .inr (dihedral (by decide : Nat.Prime 5) (by decide) val np)
  exact .inr (.inl (ten_mixed P hs dim hw))

end CatLib.SmallGlobal
