/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:27:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FirstPanels

/-! # The fifth edge joins the final slot to the first -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l : ℕ}


namespace Spelling

variable {a b d e s : Index I} (u : Spelling a) (v : Spelling b)
    (x : Spelling d) (y : Spelling e) (z : Spelling s)
local notation "A" => word F u.seq
local notation "B" => word F v.seq
local notation "D" => word F x.seq
local notation "E" => word F y.seq
local notation "S" => word F z.seq



open BraidedCategory

theorem last_action :
    ∃ f, Motion F (flat u v x y z) (joined (join z u).seq v.seq x.seq y.seq)
      (turning (a.1+b.1) d.1 e.1 s.1) f ∧
    (flatten F u v x y z).hom ≫ f =
      face4 F u v x y z ≫ (fourIso (join z u).seq v.seq x.seq y.seq F).hom := by
  obtain ⟨f,hf,eq⟩ := turn_action F (concat u.seq v.seq) x.seq y.seq z.seq
  obtain ⟨g,hg,eg⟩ := associate_action F z.seq u.seq v.seq
  have H : Regroup F (u := concat z.seq (concat u.seq v.seq)) (v := concat (concat z.seq u.seq) v.seq)
      (S ◁ (cat F u v).hom ≫ (concatIso F z.seq (concat u.seq v.seq)).hom)
      ((cat F z u).hom ▷ B ≫ (concatIso F (concat z.seq u.seq) v.seq).hom)
      (α_ S A B).inv := ⟨_,hg,by rw [Category.assoc]; exact eg⟩
  obtain ⟨k,hk,ek⟩ := (H.next F x.seq).next F y.seq
  refine ⟨_,hf.comp hk (turning (a.1+b.1) d.1 e.1 s.1) (one_mul _).symm,?_⟩
  have e₀ : (flatten F u v x y z).hom = face0 F u v x y z ≫
      (fourIso (concat u.seq v.seq) x.seq y.seq z.seq F).hom := by
    simp only [flatten,fourIso,face0,Iso.trans_hom,whiskerRightIso_hom,comp_whiskerRight,
      Category.assoc,cat,joined]
  have e₁ : (S ◁ (cat F u v).hom) ▷ D ▷ E ≫
      (fourIso z.seq (concat u.seq v.seq) x.seq y.seq F).hom ≫ k =
      (α_ S A B).inv ▷ D ▷ E ≫
      ((cat F z u).hom ▷ B) ▷ D ▷ E ≫
      (fourIso (join z u).seq v.seq x.seq y.seq F).hom := by
    simp only [fourIso,Iso.trans_hom,whiskerRightIso_hom,comp_whiskerRight,Category.assoc] at ek ⊢
    exact ek
  rw [e₀,Category.assoc,← Category.assoc (fourIso _ _ _ _ F).hom,eq,Category.assoc]
  simp only [face0,face4,turnHom,Category.assoc]
  erw [braiding_naturality_left_assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,associator_inv_naturality_middle,comp_whiskerRight,
    Category.assoc,e₁]
  simp only [comp_whiskerRight,Category.assoc]

theorem panel4 (h : Positive a b d e s) :
    Panel F (join z u) v x y (flat u v x y z)
      (flatten F u v x y z) (face4 F u v x y z) (s.1+e.1) (s.1+e.1+d.1+b.1) (s.1) (s.1+e.1+d.1) := by
  obtain ⟨ha,hb,hd,he,hs⟩ := h
  obtain ⟨f,hf,eq⟩ := last_action F u v x y z
  refine ⟨_,⟨_,hf,?_,?_⟩,eq⟩
  · rw [chord_eq _ _ (d.1+b.1) (by omega) (by omega) (by omega)]
    exact congrArg _ (cross_twist (strand_artin (a.1+b.1+d.1+e.1+s.1)) (a.1+b.1+d.1+e.1) s.1 e.1
      (d.1+b.1) le_rfl (by omega))
  · rw [chord_eq _ _ (e.1+d.1) (by omega) (by omega) (by omega)]
    have t := turn_zero (a.1+b.1) d.1 e.1 s.1
    dsimp only at t
    rw [zero_interval,show a.1+b.1+s.1 = b.1+(s.1+a.1) by omega] at t
    exact t

end Spelling
end CatLib.Frobenius.Disk
