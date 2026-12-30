/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:24:44 +08:00
-/
module

public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.FusionCategory.NearIntegral.PointedInduction
public import CatLib.FusionCategory.Indicators.OddMultiplicity

/-! # The four ordinary labels and their second indicators

An ordinary simple is a line. Its second indicator counts it exactly
when it is an involution, since every line occurs once in the square
of the self-dual exceptional simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt
open InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {ρ : SimpleClass C}
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "P" => invertibles ℂ C
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))

local notation "G" => (Skeleton C)ˣ

def point (g : G) : I := ((invertibleLabelsEquiv ℂ).symm g).val

theorem point_skeleton (g : G) : toSkeleton (point g).rep = g.val :=
  congrArg Units.val ((invertibleLabelsEquiv ℂ).apply_symm_apply g)

theorem point_invertible (g : G) : IsTensorInvertible (point g).rep :=
  ((invertibleLabelsEquiv ℂ).symm g).property

theorem point_injective : Function.Injective (point (C:=C)) := by
  intro a b e
  apply Units.ext
  rw [← point_skeleton,e,point_skeleton]

theorem point_one : point (1 : G) = U := by
  apply SimpleClass.eq_of_nonempty_rep_iso
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [point_skeleton,toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso ℂ⟩]
  rfl

def product (g l : G) : (point g).rep ⊗ (point l).rep ≅ (point (g*l)).rep :=
  (toSkeleton_eq_toSkeleton_iff.mp (by
    rw [Skeleton.toSkeleton_tensorObj,point_skeleton,point_skeleton,point_skeleton]
    rfl)).some

theorem point_inv (g : G) : fusionDualClass ℂ (point g) = point g⁻¹ := by
  let y := (point g).rep
  obtain ⟨_,_⟩ := (point_invertible g).pairing_isIso (yᘁ : C)
  have eq := toSkeleton_eq_toSkeleton_iff.mpr ⟨asIso (η_ y (yᘁ : C))⟩
  rw [Skeleton.toSkeleton_tensorObj,← Skeleton.one_eq] at eq
  change 1 = toSkeleton (point g).rep * toSkeleton (yᘁ : C) at eq
  rw [point_skeleton] at eq
  apply SimpleClass.eq_of_nonempty_rep_iso
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionDualClassRepIso ℂ _⟩,point_skeleton]
  exact (left_inv_eq_right_inv g.inv_val eq.symm).symm

variable (mem : ∀ i : SimpleClass C, (invertibles ℂ C).mem i ↔ i ≠ ρ)

include mem

theorem point_ne (g : G) : point g ≠ ρ := (mem _).mp (point_invertible g)

theorem point_surjective {i : I} (hi : i ≠ ρ) : ∃ g : G, point g = i := by
  let y : (P).Label := ⟨i,(mem _).mpr hi⟩
  exact ⟨invertibleLabelsEquiv ℂ y,congrArg Subtype.val
    ((invertibleLabelsEquiv ℂ).symm_apply_apply y)⟩

variable [Fintype (SimpleClass C)]
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)

theorem mass (rank : Fintype.card I = 5) : N = 4 := by
  have near : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  exact_mod_cast near.mass.symm.trans (four_mass rank fun i hi =>
    fusionFPDim_rep_of_invertible ℂ i ((mem i).mpr hi))

theorem indicator (p : PivotalStructure C) (g : G) :
    secondIndicator p (point g).rep = if g * g = 1 then 1 else 0 := by
  have near : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have sd : fusionDualClass ℂ ρ = ρ := near.basedRing.selfDual
  by_cases e : g * g = 1
  · rw [ite_eq_left e]
    have y : fusionDualClass ℂ (point g) = point g := by
      rw [point_inv,left_inv_eq_right_inv (inv_mul_cancel g) e]
    apply secondIndicator_of_odd_square p
      (eqToIso (congrArg SimpleClass.rep sd.symm) ≪≫ fusionDualClassRepIso ℂ ρ)
      (eqToIso (congrArg SimpleClass.rep y.symm) ≪≫ fusionDualClassRepIso ℂ (point g))
    have one : fusionMultiplicity ℂ ρ.rep ρ.rep (point g).rep = 1 := by
      exact_mod_cast (near.square_multiplicity (point_ne mem g)).trans
        (fusionFPDim_rep_of_invertible ℂ _ (point_invertible g))
    change Odd (fusionMultiplicity ℂ ρ.rep ρ.rep (point g).rep)
    rw [one]
    decide
  rw [ite_eq_right e]
  apply secondIndicator_of_not_selfDual
  rintro ⟨r⟩
  have eq : point g = fusionDualClass ℂ (point g) :=
    SimpleClass.eq_of_iso (r ≪≫ (fusionDualClassRepIso ℂ _).symm)
  rw [point_inv] at eq
  exact e (by conv_lhs => rhs; rw [point_injective eq]
              rw [mul_inv_cancel])

theorem indicator_sum (p : PivotalStructure C) {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (f : H ≃* (G)) :
    ∑ j ∈ univ.erase ρ, (n j : ℂ) * secondIndicator p j.rep =
      ((univ.filter (fun a : H => a * a = 1)).card : ℂ) := by
  have near : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  rw [← sum_boole]
  symm
  refine sum_bij (fun a _ => point (f a)) (fun a _ =>
    mem_erase.mpr ⟨point_ne mem _,mem_univ _⟩)
      (fun _ _ _ _ e => f.injective (point_injective e)) ?_ ?_
  · intro i hi
    obtain ⟨g,rfl⟩ := point_surjective mem (mem_erase.mp hi).1
    exact ⟨f.symm g,mem_univ _,by rw [f.apply_symm_apply]⟩
  · intro a _
    have e := near.ordinary_one (fun i => (mem i).mpr) (point_ne mem (f a))
    simp only [e, Nat.cast_one, Int.cast_one, one_mul,indicator mem, ← map_mul,
      map_eq_one_iff f f.injective]

end CatLib.RankFive.FourInvertibles
