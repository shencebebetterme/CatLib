/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:44:55 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.InvolutionRow
public import CatLib.Modular.HopfTranslation

/-! # The lifted involution has twist one

Tensoring the common summand of the two induction columns by the
lifted involution gives another summand over the unit. The balancing
identity therefore forces the lift to have trivial twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt IsNearIntegralAt.Spectrum
open IsNearIntegralAt.Spectrum.Column InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
open GrothendieckRing ModularDimension
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C}
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "P" => invertibles ℂ C
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)

local notation "G" => (Skeleton C)ˣ
variable [Fintype (SimpleClass (Center C))]
variable {j : SimpleClass (Center C)}
    (sq : j.rep ⊗ j.rep ≅ 𝟙_ (Center C))
local notation "J" => tensorSimplePerm j.rep sq

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem translated_vacuum {l : I} (e : j.rep.1 ≅ l.rep) (b : L) :
    vacuum ((J) b) = coeff b l := by
  let w : j.rep.1 ⊗ j.rep.1 ≅ 𝟙_ C := (Center.forget C).mapIso sq
  let s : (U).rep ≅ (tensorSimplePerm j.rep.1 w l).rep :=
    fusionUnitClassRepIso ℂ ≪≫ w.symm ≪≫ (Iso.refl _ ⊗ᵢ e) ≪≫
      (tensorSimplePermRep j.rep.1 w l).symm
  let t : ((J) b).rep.1 ≅ j.rep.1 ⊗ b.rep.1 :=
    (Center.forget C).mapIso (tensorSimplePermRep j.rep sq b)
  exact (Linear.homCongr ℂ s t).finrank_eq.trans
    (tensorSimplePerm_multiplicity j.rep.1 w l b.rep.1)

variable (mem : ∀ i : SimpleClass C, (invertibles ℂ C).mem i ↔ i ≠ ρ)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "D" => ribbonSimpleDimension (r)

theorem vacuum_twist {b : L} (v : vacuum b = 1) : T b = 1 := by
  simpa only [v,Nat.cast_one,mul_one] using
    twist_fixed p (r) (centerBraidingTwist_induced p) b

include mem

omit [Fintype (SimpleClass (Center C))] in
theorem dimension_line {l : G} (e : j.rep.1 ≅ (point l).rep) : D j = 1 := by
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p (r)
    (centerBraidingTwist_induced p),← pivotalCharacter_of,of_iso e,pivotalCharacter_of,
    h.pivotal_dimension p (point_ne mem _)]
  simp only [fusionFPDim_rep_of_invertible ℂ _ (point_invertible l),
    Complex.ofReal_one]

include sq irr in
theorem twist_line (g : G) (ne : g*g ≠ 1) (ll : (g*g)*(g*g)=1)
    (e : j.rep.1 ≅ (point (g*g)).rep) : T j = 1 := by
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have pt : ∀ i : I, i ≠ ρ → IsTensorInvertible i.rep := fun i => (mem i).mpr
  have ne' : point (g*g) ≠ U := by rw [← point_one]; exact point_injective.ne ne
  obtain ⟨b,cb,vb⟩ := h.pointed_induction pt _ (point_ne mem _) ne'
  obtain ⟨χ,row⟩ := row_exists p (r) (centerBraidingTwist_induced p) b vb
  have val : hopfLinkCharacter (r) b (of j.rep) = 1 := by
    rw [← row,RingHom.comp_apply,forgetRingHom_of,of_iso e]
    exact square_value mem irr p hs g ne ll b cb vb χ row
  have tr := twist_tensorSimplePerm (r) j sq b
  have vt : vacuum ((J) b) = 1 := (translated_vacuum sq e b).trans cb
  rw [dimension_line mem p hs e,val,vacuum_twist p hs vt,vacuum_twist p hs vb,
    one_mul,mul_one,mul_one] at tr
  exact tr.symm

end CatLib.RankFive.FourInvertibles
