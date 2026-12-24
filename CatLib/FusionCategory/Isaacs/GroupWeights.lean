/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:41:30 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.Strong
public import CatLib.Models.FiniteGroupRepresentations.ClassProducts
public import CatLib.Models.FiniteGroupRepresentations.IntrinsicDimension

/-! # The Isaacs weights in a representation category

The mass of evaluation at `g` is the group order divided by the
size of its conjugacy class. The categorical class dimension is
thus the size of the class, for every spherical pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open FiniteGroupRepresentations FiniteGroupCharacter CharacterProjector
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {G : Type} [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]
local notation "R" => FDRep ℂ G
local notation "I" => SimpleClass (FDRep ℂ G)
local notation "K" => GrothendieckRing (FDRep ℂ G)

variable (p : PivotalStructure (FDRep ℂ G)) (hs : p.IsSpherical)

include hs in
theorem group_globalDim : globalDim p = Fintype.card G := by
  let s := fun i : I => p.iso.app i.rep
  rw [← globalCategoricalDim ℂ G s,categoricalDimOfIso_eq_pivotal_sum ℂ p]
  apply Finset.sum_congr rfl
  intro i _
  have h : pivotalDimension ℂ p i.rep = pivotalDimension ℂ p (i.repᘁ : R) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := R)).symm (hs i.rep)
  rw [sq,← h]

theorem evaluation_inv (g : G) : evaluation g⁻¹ = conjugate (evaluation g) := by
  have e := regular_class_sum g⁻¹ g
  rw [inv_inv,ite_eq_left (mem_members g)] at e
  by_contra ne
  have h := (multifusionBasis ℂ R).character_orthogonality _ _ ne
  simp only [multifusionBasis_apply,multifusionBasis_dual,character_dual,conjugate_apply,
    star_star,evaluation_of] at h
  rw [h,mul_zero] at e
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') e.symm

theorem evaluation_mass (g : G) :
    (members g).card * mass (evaluation g) = (Fintype.card G : ℂ) := by
  have e := regular_class_sum g⁻¹ g
  rw [inv_inv,ite_eq_left (mem_members g)] at e
  rw [mass_eq_sum]
  simp only [character_dual,← conjugate_apply,← evaluation_inv]
  simp only [evaluation_of]
  simpa only [mul_comm] using e

theorem group_classDim (g : G) : classDim p hs (evaluation g) = (members g).card := by
  rw [classDim_eq,div_eq_iff (mass_ne_zero _),group_globalDim p hs,evaluation_mass]

include hs in
/-- A spherical pivotal character is evaluation on a singleton class,
and its representative squares to one. -/
theorem group_pivot :
    ∃ z : G, evaluation z = pivotalCharacter p ∧ members z = {z} ∧ z*z = 1 := by
  obtain ⟨z,h⟩ := evaluation_surjective (pivotalCharacter p)
  have card : (members z).card = 1 := by
    have e := group_classDim p hs z
    rw [h,pivotal_classDim] at e
    exact_mod_cast e.symm
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp card
  have hz : z = x := Finset.mem_singleton.mp (hx ▸ mem_members z)
  subst x
  refine ⟨z,h,hx,?_⟩
  have e := regular_class_sum z z
  have a (i : I) : i.rep.character z = pivotalDimension ℂ p i.rep :=
    (evaluation_of z i.rep).symm.trans ((DFunLike.congr_fun h _).trans (pivotalCharacter_of p _))
  simp only [a,Finset.card_singleton,Nat.cast_one,one_mul,← sq,hx,Finset.mem_singleton] at e
  split at e
  next he => exact inv_eq_iff_mul_eq_one.mp he
  next => exact False.elim ((globalDim_pos p hs).ne' e)

end CatLib.SphericalCharacter
