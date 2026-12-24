/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:43:27 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.GroupWeights
public import CatLib.Models.FiniteGroupRepresentations.CentralShift

/-! # Representation categories of finite groups are strongly Isaacs

Etingof, Nikshych and Ostrik, Theorem 5.7(i). We prove (5.1) for
ordinary dimensions. With another spherical pivot, the target product
is translated by the corresponding central involution. Fixing either
of the first two factors gives an integral witness for divisibility.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open FiniteGroupRepresentations FiniteGroupCharacter CharacterProjector
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {G : Type} [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]
local notation "R" => FDRep ℂ G
local notation "I" => SimpleClass (FDRep ℂ G)
local notation "K" => GrothendieckRing (FDRep ℂ G)

variable (p : PivotalStructure (FDRep ℂ G)) (hs : p.IsSpherical)

variable {n : ℕ} {z : G} (dim : ∀ i : SimpleClass (FDRep ℂ G),
  pivotalDimension ℂ p i.rep = i.rep.character z)
local notation "E" => evaluation (G := G)
include dim

theorem group_joint_sum (x y : G) (a : Fin n → G) :
    joint p hs 0 (E x) (E y) (fun j => E (a j)) =
      (∑ i : I, i.rep.character x * i.rep.character y *
        ∏ j, (members (a j)).card * i.rep.character (a j) / i.rep.character z) *
          ((members x).card * (members y).card : ℂ) := by
  have h := joint_quotient p hs 0 (E x) (E y) (fun j => E (a j))
  simp only [Rat.cast_zero,sub_zero,Complex.cpow_one,value_zero,group_classDim,evaluation_of,dim] at h
  exact (div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (members_pos x).ne')
    (Nat.cast_ne_zero.mpr (members_pos y).ne'))).mp h

theorem group_joint (single : members z = {z}) (sqz : z*z = 1) (x y : G) (a : Fin n → G) :
    joint p hs 0 (E x) (E y) (fun j => E (a j)) / globalDim p =
      (completions (Fin.cons x (Fin.cons y a)) (z^n)).card := by
  rw [group_joint_sum p hs dim,Finset.sum_mul,tuple_count single sqz,group_globalDim p hs,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem group_joint_fixed (single : members z = {z}) (sqz : z*z = 1) (x y : G) (a : Fin n → G) :
    joint p hs 0 (E x) (E y) (fun j => E (a j)) / globalDim p / classDim p hs (E x) =
      (completions (Fin.cons y a) (x*z^n)).card := by
  rw [group_joint_sum p hs dim,group_globalDim p hs,group_classDim,
    div_right_comm,mul_comm ((members x).card : ℂ),← mul_assoc,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (members_pos x).ne'),Finset.sum_mul,
    fixed_count single sqz,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

omit dim in
/-- Equation (5.1). The set `completions b 1` consists of the tuples
with product one and entries in the conjugacy classes of `b`. -/
theorem group_joint_ordinary (ordinary : ∀ i : I, pivotalDimension ℂ p i.rep = degree i)
    (x y : G) (a : Fin n → G) :
    joint p hs 0 (E x) (E y) (fun j => E (a j)) / globalDim p =
      (completions (Fin.cons x (Fin.cons y a)) 1).card := by
  have s : members (1 : G) = {1} := by
    ext g
    simp [members,classMembers,ConjClasses.mk_eq_mk_iff_isConj]
  simpa only [one_pow] using group_joint p hs (z := 1) ordinary s (one_mul _) x y a

omit dim in
theorem group_strong : IsStronglyIsaacs p hs := by
  obtain ⟨z,h,s,t⟩ := group_pivot p hs
  have e (i : I) : pivotalDimension ℂ p i.rep = i.rep.character z := by
    rw [← pivotalCharacter_of,← h,evaluation_of]
  intro n χ ψ η
  obtain ⟨x,rfl⟩ := evaluation_surjective χ
  obtain ⟨y,rfl⟩ := evaluation_surjective ψ
  choose a ha using fun j => evaluation_surjective (η j)
  rw [← funext ha]
  apply strong_of_divisible
  · rw [group_joint_fixed p hs e s t]
    exact isIntegral_natCast _
  · have symm : joint p hs 0 (E x) (E y) (fun j => E (a j)) =
        joint p hs 0 (E y) (E x) (fun j => E (a j)) := by
      rw [group_joint_sum p hs e,group_joint_sum p hs e]
      simp_rw [mul_comm (FDRep.character _ x),mul_comm ((members x).card : ℂ)]
    rw [symm,group_joint_fixed p hs e s t]
    exact isIntegral_natCast _

end CatLib.SphericalCharacter
