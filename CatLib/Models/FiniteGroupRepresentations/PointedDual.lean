/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:51:34 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.LinearCharacter
public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.GroupTheory.CharacterCount

/-! # Recovering a finite group from its pointed representation category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
set_option maxHeartbeats 750000
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Type) [Group G] [Fintype G]
local instance countNeZero : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
local notation "R" => FDRep k G
local notation "U" => (Skeleton (R))ˣ
set_option backward.isDefEq.respectTransparency false

theorem line_dimension (x : U) : Module.finrank k (rep x).V = 1 := by
  let : Simple (𝟙_ (R)) := FusionCategory.simpleUnit k
  let := (invertible x).simple
  let i := SimpleClass.of (rep x)
  have e := SimpleClass.repOfIso (rep x)
  have d := fusionFPDim_rep_of_invertible k i ((invertible x).of_iso e.symm)
  rw [fusionFPDim_iso k e,fusionFPDim_eq_finrank] at d
  exact_mod_cast d

def lineValue (x : U) : G →* k where
  toFun := (rep x).character
  map_one' := by rw [FDRep.char_one,line_dimension,Nat.cast_one]
  map_mul' g h := by
    let V := rep x
    obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
      (line_dimension k G x) (V.ρ g)
    change LinearMap.trace k V.V (V.ρ (g*h)) =
      LinearMap.trace k V.V (V.ρ g) * LinearMap.trace k V.V (V.ρ h)
    rw [map_mul,hc]
    simp [V,line_dimension,show (LinearMap.id : Module.End k V.V) = 1 from rfl]

def lineCharacter : (U) →* (G →* kˣ) :=
  MonoidHom.mk' (fun x => (lineValue k G x).toHomUnits) fun x y => by
    ext g
    change (rep (x*y)).character g = (rep x).character g * (rep y).character g
    rw [← FDRep.char_iso (pair x y),FDRep.char_tensor]
    rfl

theorem line_injective : Function.Injective (lineCharacter k G) := by
  intro x y e
  have t : (rep x).character = (rep y).character :=
    funext fun g => congrArg (fun f : G →* kˣ => (f g : k)) e
  let : Simple (𝟙_ (R)) := FusionCategory.simpleUnit k
  let := (invertible x).simple
  let := (invertible y).simple
  let := invertibleOfNonzero (NeZero.ne (Nat.card G : k))
  have iso : Nonempty (rep x ≅ rep y) := by
    by_contra no
    have h := FDRep.char_orthonormal (rep x) (rep y)
    rw [ite_eq_right no,t,FDRep.char_orthonormal,ite_eq_left ⟨Iso.refl _⟩] at h
    norm_num at h
  apply Units.ext
  simpa only [rep,toSkeleton_fromSkeleton_obj] using toSkeleton_eq_toSkeleton_iff.mpr iso


open scoped IsMulCommutative in
theorem pointed_dual_over (pt : IsPointedTensorCategory (C := R)) :
    IsMulCommutative G ∧ Nonempty ((U) ≃* G) := by
  have u : Nat.card (U) = Nat.card G := by
    exact_mod_cast ((pointed_iff_card_units k).mp pt).trans (globalFPDim k G)
  have c := character_count k G
  have p : 0 < Nat.card (G →* kˣ) := Nat.pos_of_mul_pos_right (c.symm ▸ Nat.card_pos)
  let := Nat.finite_of_card_ne_zero p.ne'
  let := Nat.finite_of_card_ne_zero (u.trans_ne Nat.card_pos.ne')
  have lower := Nat.card_le_card_of_injective _ (line_injective k G)
  have eq : Nat.card (G →* kˣ) = Nat.card G :=
    le_antisymm (c ▸ Nat.le_mul_of_pos_right _ Nat.card_pos) (u ▸ lower)
  have ab : IsMulCommutative G := by
    rw [← commutator_eq_bot_iff,← Subgroup.card_eq_one]
    exact Nat.eq_of_mul_eq_mul_left p (by rw [c,mul_one,eq])
  let e := MulEquiv.ofBijective (lineCharacter k G)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨line_injective k G,u.trans eq.symm⟩)
  obtain ⟨d⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k
  exact ⟨ab,⟨e.trans d⟩⟩

end CatLib.FiniteGroupRepresentations

open CategoryTheory in
theorem CatLib.FiniteGroupRepresentations.pointed_dual (G : Type) [Group G] [Fintype G]
    (pt : IsPointedTensorCategory (C := FDRep ℂ G)) :
    IsMulCommutative G ∧ Nonempty ((Skeleton (FDRep ℂ G))ˣ ≃* G) :=
  pointed_dual_over ℂ G pt
