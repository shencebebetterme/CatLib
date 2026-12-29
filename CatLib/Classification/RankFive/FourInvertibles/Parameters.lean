/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:47:30 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Catalog
public import CatLib.Classification.RankFive.FourInvertibles.Signed
public import CatLib.Classification.RankFive.FourInvertibles.Moments
public import CatLib.FusionCategory.NearIntegral.Spectrum.Conductor

/-! # The exceptional coefficient at order four

We apply the near-integral spectrum of the center to the four ordinary
lines. The number of involutions is the second indicator sum. Over C₄
the extra translated pair eliminates the remaining multiplier two.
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
open ModularDimension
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
    (size : Nat.card (Skeleton C)ˣ = 4)
local notation "H" => (fun p : PivotalStructure C =>
    ∑ i ∈ univ.erase ρ, (n i : ℂ) * secondIndicator p i.rep)

include mem size

omit [Fintype (SimpleClass (Center C))] in
theorem indicator_count (p : PivotalStructure C) :
    ∃ b : ℕ, (b = 2 ∨ b = 4) ∧ H p = b ∧
      (b = 2 → Nonempty (Multiplicative (ZMod 4) ≃* (G))) := by
  let : Finite (Skeleton C)ˣ := Nat.finite_of_card_ne_zero (by omega)
  rcases (ModularData.nonempty_mulEquiv_of_card_le_five (Skeleton C)ˣ).2.2.1 size
    with e|e
  · refine ⟨2,Or.inl rfl,(indicator_sum mem p e.some.symm).trans ?_,fun _ => ⟨e.some.symm⟩⟩
    congr 1
  · refine ⟨4,Or.inr rfl,(indicator_sum mem p e.some.symm).trans ?_,by omega⟩
    congr 1

variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {p : PivotalStructure C} {z : SimpleClass (Center C)} {a : ℕ}
    (W : Column ρ p (a:ℤ) z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "x" => pivotalDimension ℂ p ρ.rep
local notation "R" => (x - W.σ x)
local notation "A" => fun j : L => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : L => (coeff j ρ : ℤ)
local notation "J" => fun i : L => 2*B i-(a:ℤ)*A i

include rank irr W

theorem multiplier : a = 1 := by
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have ha : 0 < a := by exact_mod_cast W.mp
  obtain ⟨d,s,sf,dp,ds,three,four⟩ := discriminant ha
  have eq : N*((a:ℤ)^2*N+4) = 16*((a:ℤ)^2+1) := by rw [mass mem rank]; ring
  have square : R^2 = 16*((a:ℂ)^2+1) := by rw [W.radical_square,eq]; push_cast; rfl
  let l := ribbonTwistLevel (r)
  let : NeZero l := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p W.hs (r) (centerBraidingTwist_induced p)
  obtain ⟨χ,quad,even,dvd,fixed⟩ := W.radical_character h sf (eq.trans ds)
  obtain ⟨b,hb,ev,cyclic⟩ := indicator_count mem size p
  have ne : (u) ≠ z := fun e => W.nontrivial
    (e ▸ IsNearIntegralAt.Spectrum.Column.unit (p:=p) (C:=C))
  have sym (i j : L) : S i j = S j i := by simp only [centerNormalizedS,Matrix.of_apply,
    sMatrix_swap (r) i j]
  have vac : A (u) = 1 ∧ B (u) = 0 := W.independent (by
    rw [← decomp h p (u)]
    simpa using IsNearIntegralAt.Spectrum.Column.unit (p:=p) (C:=C))
  have ju : J (u) = -a := by simp only [vac.1,vac.2]; ring
  have jz : J z = a := by simp only [(W.masses h).1,(W.masses h).2]; ring
  have sign : (secondIndicator p ρ.rep).re ≤ 1 := by
    rcases secondIndicator_simple p ρ.rep with t|t|t <;> norm_num [t]
  refine moment_restriction M ha hb ne ?_ ?_ sym dp three four square quad even dvd ?_
    (J) (W.radical_row h) ju jz sign ?_ ?_
  · simpa only [inv_inv] using vacuum_twist p W.hs (C:=C) vacuum_unit
  · simpa only [inv_inv] using vacuum_twist p W.hs W.vacuum_one
  · simpa only [inv_inv] using fixed
  · simp only [inv_inv]
    rw [← ev]
    simpa only [Int.cast_natCast] using (W.twist_second h).2
  · intro two cb
    subst a
    simpa only [inv_inv] using signed_pair mem irr W rank (cyclic cb).some

end CatLib.RankFive.FourInvertibles
