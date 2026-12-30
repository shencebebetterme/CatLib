/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:26:35 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.PositiveTwist
public import CatLib.Models.TambaraYamagami.Twists
public import CatLib.Models.TambaraYamagami.Unitary
public import CatLib.Models.TambaraYamagami.IntrinsicRules
public import CatLib.FusionCategory.Witt.CenterPositivity

/-! # Positive twists and connected étale support in a Tambara–Yamagami category

The vacuum channel distinguishes the two ribbon structures without
choosing a pivotal normalization. In particular the duality line can
occur in a connected étale algebra only at one specific Gauss root.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory FusionCenter FusionTable IsSymmetricBicharacter
attribute [local instance] BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

theorem NormalBasis.positive_duality_twist {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C] (P : NormalBasis A C)
    {r : RibbonStructure C} (pos : PositiveRibbon r) :
    P.basis.twist r.toBraidingTwist .duality * P.parameter.α =
      (fusionFPDim ℂ (P.basis.X .duality) : ℂ) * P.τ := by
  obtain ⟨j,t,⟨i⟩⟩ := P.basis.dual_label P.generates P.unitIso .duality
  cases j with
  | grp a => simp [allowed] at t
  | duality =>
    let : ExactPairing (P.basis.X .duality) (P.basis.X .duality) := exactPairingCongrRight i.symm
    have u := P.basis.positive_twist_vacuum P.unital P.generates .duality t pos
    rw [P.rSymbol,P.associator, fSymbol_duality_four_grp_grp, BraidingParameter.exchange,
      P.parameter.q.property.zero, map_zero_left (χ:=P.χ)] at u
    simpa using u

namespace CatalogRow
variable {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d} (R : CatalogRow A h)

theorem numbering_fpDim (P : Realization ℂ h) (a : Label A) :
    fusionFPDim ℂ (R.numbering P a).rep = dimension A a := by
  exact fpDim_of_labels ℂ (R.numbering P) (R.multiplicity P) a

include R in
theorem has_positive_ribbon (P : BraidedRealization ℂ h) :
    ∃ r : RibbonStructure P.C, PositiveRibbon r := by
  obtain ⟨U⟩ := R.unitary_of_table P.toRealization
  exact pseudoUnitary_iff_positiveRibbon.mp U.pseudoUnitary

variable (P : BraidedRealization ℂ h) {B : P.C} [MonObj B]

theorem etale_twist {r : RibbonStructure P.C} (pos : PositiveRibbon r)
    (ha : IsConnectedEtaleAlgebraObject ℂ B) {a : Label A}
    (f : (R.numbering P.toRealization a).rep ⟶ B) (hf : f ≠ 0) :
    (R.basis P.toRealization).basis.twist r.toBraidingTwist a = 1 := by
  have u : ∃ g : (R.basis P.toRealization).basis.X a ⟶ B, g ≠ 0 := by
    rw [R.objects]
    exact ⟨f,hf⟩
  obtain ⟨g,hg⟩ := u
  exact (R.basis P.toRealization).basis.twist_eq_one_of_hom
    (R.basis P.toRealization).generates r.toBraidingTwist (pos.twist_eq_id ha) g hg

theorem etale_group (ha : IsConnectedEtaleAlgebraObject ℂ B)
    (a : A) (f : (R.numbering P.toRealization (.grp a)).rep ⟶ B) (hf : f ≠ 0) :
    (R.basis P.toRealization).χ a a = 1 := by
  obtain ⟨r,pos⟩ := R.has_positive_ribbon P
  have t := R.etale_twist P pos ha f hf
  rw [NormalBasis.group_twist] at t
  exact Units.ext t

theorem etale_duality (ha : IsConnectedEtaleAlgebraObject ℂ B)
    (f : (R.numbering P.toRealization .duality).rep ⟶ B) (hf : f ≠ 0) :
    (R.basis P.toRealization).parameter.α =
      (Real.sqrt (Fintype.card A) : ℂ) * (R.basis P.toRealization).τ := by
  obtain ⟨r,pos⟩ := R.has_positive_ribbon P
  have t := R.etale_twist P pos ha f hf
  have s := (R.basis P.toRealization).positive_duality_twist pos
  rw [t,one_mul,R.objects,R.numbering_fpDim,dimension_duality] at s
  exact s

end CatalogRow
end CatLib.TambaraYamagami
