/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:46:29 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Boson
public import CatLib.Modular.RadicalPair

/-! # Two disjoint integral contrasts from the central involution

The central involution translates the vacuum and its exceptional Galois
column to another twist-fixed pair. Both translated labels have zero
vacuum multiplicity. Their entries differ from the original entries by
signs, all positive on the four distinguished labels.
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
open GrothendieckRing ModularDimension CongruenceProjection
set_option quotPrecheck false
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
variable (mem : ∀ i : SimpleClass C, (invertibles ℂ C).mem i ↔ i ≠ ρ)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {p : PivotalStructure C} {z : SimpleClass (Center C)} (W : Column ρ p 2 z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "χ" => hopfLinkCharacter (r)
local notation "D" => ribbonSimpleDimension (r)

include mem irr W

theorem signed_pair (rank : Fintype.card I = 5) (f : Multiplicative (ZMod 4) ≃* (G)) :
    ∃ k l s, SignedContrast (S) (u) z k l s ∧ T k = 1 ∧ T l = 1 := by
  obtain ⟨g,j,ne,ll,_,⟨e⟩,⟨sq⟩⟩ := fourth_line mem irr rank W f
  let J := tensorSimplePerm j.rep sq
  have invol (i : L) : J (J i) = i := J.symm_apply_apply i
  have tj := twist_line sq mem irr p W.hs g ne ll e
  have dj := dimension_line mem p W.hs e
  have tv := vacuum_twist p W.hs vacuum_unit
  have tz := vacuum_twist p W.hs W.vacuum_one
  have translate (i : L) : T (J i) = T i * χ i (of j.rep) := by
    simpa only [dj,tj,mul_one,one_mul,J] using twist_tensorSimplePerm (r) j sq i
  have tk : T (J (u)) = 1 := by
    rw [translate,tv,one_mul,hopfLinkCharacter_simple,sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension,ribbonTrace_id_eq_ribbonSimpleDimension,
      dj,W.dim_eq,IsNearIntegralAt.Spectrum.Column.unit,div_one]
  have tl : T (J z) = 1 := by
    rw [translate,tz,one_mul,hopfLinkCharacter_simple,W.row,
      ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,
      ← W.dim_eq j,dj,
      map_one,mul_one,div_self (W.nz z)]
  have sqv (i : L) : χ i (of j.rep) ^ 2 = 1 := by
    rw [pow_two,← map_mul,← of_tensor,of_iso sq,of_unit,map_one]
  have lift (i : L) : ∃ s : ℤ, s^2 = 1 ∧ (s:ℂ) = χ i (of j.rep) := by
    rcases sq_eq_one_iff.mp (sqv i) with v|v
    · exact ⟨1,by norm_num,by simp [v]⟩
    exact ⟨-1,by norm_num,by simp [v]⟩
  choose s ss sv using lift
  have sign (i : L) (a : T i = 1) (b : T (J i) = 1) : s i = 1 := by
    rw [translate,a,one_mul,← sv] at b
    exact_mod_cast b
  have other : point (g*g) ≠ U := by rw [← point_one];exact point_injective.ne ne
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have vk : vacuum (J (u)) = 0 := by
    rw [show vacuum (J (u)) = _ from translated_vacuum sq e (u)]
    let t : (u).rep.1 ≅ (U).rep := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫
      (fusionUnitClassRepIso ℂ).symm
    rw [coeff,(Linear.homCongr ℂ (Iso.refl _) t).finrank_eq,simpleClass_hom_finrank,
      ite_eq_right other]
  have vl : vacuum (J z) = 0 := (translated_vacuum sq e z).trans
    (W.coeff_nonunit h _ (point_ne mem _) other)
  have dis (i a : L) (vi : vacuum i = 1) (va : vacuum a = 0) : i ≠ a :=
    fun e' => one_ne_zero (vi.symm.trans ((congrArg vacuum e').trans va))
  have uz : (u) ≠ z := fun eq => W.nontrivial
    (eq ▸ IsNearIntegralAt.Spectrum.Column.unit (p:=p) (C:=C))
  refine ⟨J (u),J z,s,⟨dis _ _ vacuum_unit vk,dis _ _ vacuum_unit vl,dis _ _ W.vacuum_one vk,
    dis _ _ W.vacuum_one vl,J.injective.ne uz,ss,sign _ tv tk,sign _ tz tl,
    sign _ tk (by rw [invol,tv]),sign _ tl (by rw [invol,tz]),?_⟩,tk,tl⟩
  intro i
  simp only [centerNormalizedS,Matrix.of_apply,J,sMatrix_tensorSimplePerm,sv]
  ring

end CatLib.RankFive.FourInvertibles
