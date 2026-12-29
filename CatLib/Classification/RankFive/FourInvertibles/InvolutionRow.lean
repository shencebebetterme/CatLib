/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:43:47 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Lift
public import CatLib.FusionCategory.Codegree.CharacterMoments
public import CatLib.Modular.RibbonModularRelation

/-! # The row over the involution is trivial on it

Let g generate C₄ and let b be the induced-unit summand whose
restriction contains g². The row character of b is real on g.
Indeed, the cross entry with the summand over g is real when read
from the other direction, since g² and the exceptional label are
self-dual. Consequently the row character of b is trivial on g².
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
open scoped ComplexConjugate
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
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "D" => ribbonSimpleDimension (r)
local notation "K" => GrothendieckRing C

omit [Fintype (SimpleClass (Center C))] in
private theorem real_value (χ : K →+* ℂ) (i : I) (hi : fusionDualClass ℂ i = i) :
    conj (χ (of i.rep)) = χ (of i.rep) := by
  rw [← character_dual_object,← of_iso (fusionDualClassRepIso ℂ i),hi]

include mem irr

theorem square_value (g : G) (ne : g*g ≠ 1) (ll : (g*g)*(g*g)=1)
    (b : L) (cb : coeff b (point (g*g)) = 1) (vb : vacuum b = 1)
    (χ : K →+* ℂ) (row : χ.comp forgetRingHom = hopfLinkCharacter (r) b) :
    χ (of (point (g*g)).rep) = 1 := by
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have pt : ∀ i : I, i ≠ ρ → IsTensorInvertible i.rep := fun i => (mem i).mpr
  have ne' : point (g*g) ≠ U := by rw [← point_one]; exact point_injective.ne ne
  have ng : point g ≠ U := by
    rw [← point_one]
    exact point_injective.ne (fun e => ne (by rw [e,one_mul]))
  obtain ⟨a,ca,va⟩ := h.pointed_induction pt _ (point_ne mem g) ng
  obtain ⟨ψ,other⟩ := row_exists p (r) (centerBraidingTwist_induced p) a va
  have cross : D b * χ (of a.rep.1) = D a * ψ (of b.rep.1) := by
    have q := (row_value p (r) χ b row a).trans
      ((congrArg (fun z : ℂ => z / ∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
        (sMatrix_swap (r) b a)).trans (row_value p (r) ψ a other b).symm)
    rw [vacuum_entry,vacuum_entry,div_mul_eq_mul_div,div_mul_eq_mul_div] at q
    simp only [ribbonTrace_id_eq_ribbonSimpleDimension] at q
    exact (div_left_inj' (sphericalGlobalDimension_ne_zero p hs)).mp q
  have self : fusionDualClass ℂ (point (g*g)) = point (g*g) := by
    rw [point_inv,left_inv_eq_right_inv (inv_mul_cancel _) ll]
  have real (φ : K →+* ℂ) : conj (φ (of ρ.rep)) = φ (of ρ.rep) :=
    real_value φ ρ h.basedRing.selfDual
  rw [h.pointed_formula pt irr _ (point_ne mem g) ng a ca va,
    h.pointed_formula pt irr _ (point_ne mem _) ne' b cb vb] at cross
  have q := congrArg (starRingEnd ℂ) cross
  simp only [map_add,map_mul,map_one,map_zsmul,ribbonSimpleDimension_real,real,
    real_value ψ _ self] at q cross
  have eq : conj (χ (of (point g).rep)) = χ (of (point g).rep) := by
    exact add_left_cancel (add_right_cancel
      (mul_left_cancel₀ (ribbonSimpleDimension_ne_zero (r) b) (q.trans cross.symm)))
  have inv : χ (of (point g⁻¹).rep) = χ (of (point g).rep) := by
    rw [← point_inv,of_iso (fusionDualClassRepIso ℂ _),character_dual_object,eq]
  rw [← of_iso (product _ _),of_tensor,map_mul]
  calc
    _ = χ (of (point g).rep) * χ (of (point g⁻¹).rep) := by rw [inv]
    _ = 1 := by rw [← map_mul,← of_tensor,of_iso (product _ _),mul_inv_cancel,
      point_one,of_iso (fusionUnitClassRepIso ℂ),of_unit,map_one]

end CatLib.RankFive.FourInvertibles
