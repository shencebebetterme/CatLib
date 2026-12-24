/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:29:05 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Kernel

/-! # Assembly of binary and ternary channels

Taking a full resolution of either tensor factor gives the same
canonical element for a tensor product. Transporting between the
two parenthesizations gives the unweighted associativity identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory Finset MonoidalPreadditive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {I : Type*} [Fintype I] (R : I ≃ SimpleClass C) (S X Y Z : C) [Simple S]

theorem kernel_tensor_left :
    ∑ i, kernel S ((R i).rep ⊗ Y) ≫ kernel (R i).rep X ▷ line Y =
      kernel S (X ⊗ Y) := by
  let J := Σ i, mult (R i).rep X
  let v (p : J) := vertex (R p.1).rep X p.2 ▷ Y
  have t : ∑ p, dagger (v p) ≫ v p = 𝟙 (X ⊗ Y) := by
    rw [Fintype.sum_sigma]
    simp only [v,dagger_whiskerRight,← comp_whiskerRight,← sum_whiskerRight,total,id_whiskerRight]
  have e := kernel_resolution S (Z := fun p : J => (R p.1).rep ⊗ Y) v t
  rw [Fintype.sum_sigma] at e
  simp only [kernel,sum_whiskerRight,Preadditive.comp_sum,paired_right]
  simpa only [v,kernel] using e

theorem kernel_tensor_right :
    ∑ i, kernel S (X ⊗ (R i).rep) ≫ line X ◁ kernel (R i).rep Y =
      kernel S (X ⊗ Y) := by
  let J := Σ i, mult (R i).rep Y
  let v (p : J) := X ◁ vertex (R p.1).rep Y p.2
  have t : ∑ p, dagger (v p) ≫ v p = 𝟙 (X ⊗ Y) := by
    rw [Fintype.sum_sigma]
    simp only [v,dagger_whiskerLeft,← whiskerLeft_comp,← whiskerLeft_sum,total,whiskerLeft_id]
  have e := kernel_resolution S (Z := fun p : J => X ⊗ (R p.1).rep) v t
  rw [Fintype.sum_sigma] at e
  simp only [kernel,whiskerLeft_sum,Preadditive.comp_sum,paired_left]
  simpa only [v,kernel] using e

theorem kernel_assoc :
    (∑ i, kernel S ((R i).rep ⊗ Z) ≫ kernel (R i).rep (X ⊗ Y) ▷ line Z) ≫
        (α_ (line X) (line Y) (line Z)).hom =
      ∑ i, kernel S (X ⊗ (R i).rep) ≫ line X ◁ kernel (R i).rep (Y ⊗ Z) := by
  rw [kernel_tensor_left,kernel_tensor_right,paired_assoc,
    kernel_transport _ _ (associator_unitary _ _ _)]

theorem kernel_pre [Simple X] (e : X ≅ S) (h : IsUnitaryIso e) :
    paired e.hom ≫ kernel S Y = kernel X Y := by
  rw [kernel,Preadditive.comp_sum]
  simp only [paired_comp]
  refine (tight_kernel _ 1 ?_).trans (one_smul _ _)
  intro f
  have t := congrArg (e.hom ≫ ·) (resolve (e.inv ≫ f))
  simpa only [DaggerCategory.dagger_comp,show dagger e.hom = _ from h,
    Preadditive.comp_sum,assoc,e.hom_inv_id_assoc,e.inv_hom_id_assoc,one_smul] using t

theorem kernel_chain [Simple X] :
    ∑ i, kernel X (R i).rep ≫ kernel (R i).rep Y = kernel X Y := by
  let j := R.symm (SimpleClass.of X)
  let e : X ≅ (R j).rep := phase ((SimpleClass.repOfIso X).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (R.apply_symm_apply _).symm))
  have u : IsUnitaryIso e := phase_unitary _
  rw [Fintype.sum_eq_single j,kernel_of_unitary e u,kernel_pre _ _ _ _ u]
  intro i n
  have d : ¬ Nonempty (X ≅ (R i).rep) := fun q =>
    n (R.injective ((R i).of_rep.symm.trans
      ((SimpleClass.of_eq_iff.mpr q).symm.trans (R.apply_symm_apply _).symm)))
  rw [kernel_of_disjoint d,zero_comp]

end CatLib.LongoRehren
