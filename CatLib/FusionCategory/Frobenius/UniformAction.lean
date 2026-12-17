/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:33:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformLayout
public import CatLib.FusionCategory.Frobenius.GeneratorSplitting
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # The corrected interval operators on an ordinary braid multiplicity space -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary FusionCenter
namespace Slots
variable {J : Type*} {D : J → C} (t : BraidingTwist C) (Y : C)

open BraidPadding (powerMap move_powerMap powerMap_comp powerMap_id full_balance)
variable (X : C)
local notation "D₀" => fun _ : J => X
local notation "F₀" => fun _ : Unit => X
local notation "M" => assemble (fun _ : J => X) (uniform X)

open Representation

def multiplicities (X S : C) (n : ℕ) : Representation ℂ (GroupOn n) (S ⟶ BraidPadding.word X n) :=
  braidMultiplicityAction ℂ X S n

def unbend (l : List J) : (𝟙_ C ⟶ obj (D₀) l ⊗ Y) ≃ₗ[ℂ]
    (𝟙_ C ⊗ (ᘁY : C) ⟶ BraidPadding.word X (M l).size) :=
  (tensorRightHomLinearEquiv ℂ (𝟙_ C) (ᘁY : C) Y (obj (D₀) l)).symm.trans
    (Linear.homCongr ℂ (Iso.refl _) (toPower X l))

omit [BraidedCategory C] in
theorem unbend_apply (l : List J) (v : 𝟙_ C ⟶ obj (D₀) l ⊗ Y) :
    unbend Y X l v = (tensorRightHomEquiv _ (ᘁY : C) Y _).symm v ≫ (toPower X l).hom := by
  simp only [unbend,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,Category.id_comp]
  rfl

theorem transfer (l : List J) {g} (h : (M l).Acts i d g)
    (v : 𝟙_ C ⟶ obj (D₀) l ⊗ Y) :
    unbend Y X l (v ≫ g ▷ Y) =
      unbend Y X l v ≫ BraidPadding.move X (twist (strand (M l).size) i d) := by
  let a := twist (strand (M l).size) i d
  have eq : g ≫ (toPower X l).hom = (toPower X l).hom ≫ BraidPadding.move X a := by
    have e := (h.2.symm.trans (flat_action X l a))
    rw [← Category.assoc,← Category.assoc] at e
    rw [cancel_mono] at e
    rw [e,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let E := tensorRightHomEquiv (𝟙_ C) (ᘁY : C) Y (obj (D₀) l)
  obtain ⟨u,rfl⟩ := E.surjective v
  rw [unbend_apply,unbend_apply]
  change E.symm (E u ≫ g ▷ Y) ≫ _ = (E.symm (E u) ≫ _) ≫ _
  rw [← show E (u ≫ g) = _ from tensorRightHomEquiv_naturality u g,E.symm_apply_apply,
    E.symm_apply_apply,Category.assoc,eq,Category.assoc]

theorem transfer_dual (l : List J) {g} (h : (M l).Acts i d g)
    (x : Module.Dual ℂ (𝟙_ C ⊗ (ᘁY : C) ⟶ BraidPadding.word X (M l).size)) :
    (unbend Y X l).dualMap
      ((multiplicities X (𝟙_ C ⊗ (ᘁY : C)) (M l).size).dual
        (twist (strand (M l).size) i d)⁻¹ x) =
      (column (g ▷ Y)).dualMap ((unbend Y X l).dualMap x) := by
  ext v
  change x (unbend Y X l v ≫ BraidPadding.move X (twist (strand (M l).size) i d)⁻¹⁻¹) =
    x (unbend Y X l (v ≫ g ▷ Y))
  rw [inv_inv,transfer Y X l h]

theorem from_plain {l : List J} {g} (h : Plain t (D₀) l g) :
    ∃ i d, (M l).Acts i d g := by
  cases h with
  | interval u v z => exact ⟨_,_,plain_acts t X u v z⟩

theorem to_plain (l : List J) (h : i+d ≤ (M l).size) :
    ∃ g, Plain t (D₀) l g ∧ (M l).Acts i d g := by
  rw [uniform_size] at h
  let u := l.take i
  let v := (l.drop i).take d
  let z := (l.drop i).drop d
  have hu : (M u).size = i := by rw [uniform_size,List.length_take,min_eq_left (by omega)]
  have hv : (M v).size = d := by
    rw [uniform_size,List.length_take,List.length_drop,min_eq_left (by omega)]
  have h' : l = u ++ (v ++ z) := by simp [u,v,z]
  suffices ∀ w : List J, w = u ++ (v ++ z) →
      ∃ g, Plain t (D₀) w g ∧ (M w).Acts i d g from this l h'
  rintro _ rfl
  exact ⟨_,.interval u v z,hu ▸ hv ▸ plain_acts t X u v z⟩

/-- Semisimplicity on ordinary tensor powers suffices, with no condition on
which packets occur in the original colored word. -/
theorem plain_split_at (l : List J)
    (ss : ∀ (S : C), IsSemisimpleRepresentation
      ((multiplicities X S l.length).dual.comp (endpointPerm l.length).ker.subtype)) :
    SplitFamily (plainFamily t (D₀) l Y) := by
  have h := ss (𝟙_ C ⊗ (ᘁY : C))
  rw [← uniform_size X l] at h
  rw [pure_intervals] at h
  refine of_split_on_generators _ _ _ (unbend Y X l).dualMap h ?_ ?_
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨i,d,ha⟩ := from_plain t X hg
    exact ⟨_,intervals_mem i d (Nat.zero_le _) ha.1,transfer_dual Y X l ha⟩
  · rintro _ (h'|⟨i,d,_,hi,rfl⟩)
    · exact h'.elim
    obtain ⟨g,hg,ha⟩ := to_plain t X l hi
    exact ⟨_,⟨g,hg,rfl⟩,transfer_dual Y X l ha⟩

theorem plain_split (l : List J)
    (ss : ∀ (S : C) (n : ℕ), IsSemisimpleRepresentation
      ((multiplicities X S n).dual.comp (endpointPerm n).ker.subtype)) :
    SplitFamily (plainFamily t (D₀) l Y) :=
  plain_split_at t Y X l (fun S => ss S _)

end Slots
end CatLib.Frobenius.Disk
