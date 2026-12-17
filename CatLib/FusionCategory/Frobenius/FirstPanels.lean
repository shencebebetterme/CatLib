/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:25:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JoinMotion

/-! # The four edges within the cut of the cyclic list -/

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



abbrev flat := concat (joined u.seq v.seq x.seq y.seq) z.seq

def flatten : five F u v x y z ≅ word F (flat u v x y z) :=
  whiskerRightIso (fourIso u.seq v.seq x.seq y.seq F) S ≪≫
    concatIso F (joined u.seq v.seq x.seq y.seq) z.seq

def Positive (a b d e s : Index I) :=
  0 < a.1 ∧ 0 < b.1 ∧ 0 < d.1 ∧ 0 < e.1 ∧ 0 < s.1

variable (h : Positive a b d e s)
include h

theorem panel0 : Panel F (join u v) x y z (flat u v x y z)
    (flatten F u v x y z) (face0 F u v x y z) (s.1) (s.1+e.1+d.1) (s.1+e.1) (a.1+b.1+d.1+e.1+s.1) := by
  obtain ⟨ha,hb,hd,he,hs⟩ := h
  refine ⟨_,(Motion.id F (flat u v x y z) (fun _ => 1) rfl).links ?_ ?_,?_⟩
  · simp only [middlePair]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)
  · simp only [firstPair,merge]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)
  · simp only [flatten,fourIso,face0,Iso.trans_hom,whiskerRightIso_hom,comp_whiskerRight,
      Category.assoc,Category.comp_id,cat,join,joined]

theorem panel1 : Panel F u (join v x) y z (flat u v x y z)
    (flatten F u v x y z) (face1 F u v x y z) (s.1) (s.1+e.1+d.1+b.1) (s.1+e.1) (a.1+b.1+d.1+e.1+s.1) := by
  obtain ⟨ha,hb,hd,he,hs⟩ := h
  have H := join_action F u.seq v.seq x.seq (𝟙 A)
  simp only [id_whiskerRight,Category.id_comp] at H
  obtain ⟨f,hf,eq⟩ := (H.next F y.seq).next F z.seq
  refine ⟨_,hf.links ?_ ?_,eq⟩
  · simp only [middlePair,merge]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)
  · simp only [firstPair,merge]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)

theorem panel2 : Panel F u v (join x y) z (flat u v x y z)
    (flatten F u v x y z) (face2 F u v x y z) (s.1) (s.1+e.1+d.1+b.1) (s.1+e.1+d.1) (a.1+b.1+d.1+e.1+s.1) := by
  obtain ⟨ha,hb,hd,he,hs⟩ := h
  have H := join_action F (concat u.seq v.seq) x.seq y.seq (cat F u v).hom
  obtain ⟨f,hf,eq⟩ := H.next F z.seq
  refine ⟨_,hf.links ?_ ?_,eq⟩
  · simp only [middlePair,merge]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)
  · simp only [firstPair,merge]
    rw [show s.1+(d.1+e.1) = s.1+e.1+d.1 by omega]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)

theorem panel3 : Panel F u v x (join y z) (flat u v x y z)
    (flatten F u v x y z) (face3 F u v x y z) (s.1+e.1) (s.1+e.1+d.1+b.1) (s.1+e.1+d.1) (a.1+b.1+d.1+e.1+s.1) := by
  obtain ⟨ha,hb,hd,he,hs⟩ := h
  have H := join_action F (concat (concat u.seq v.seq) x.seq) y.seq z.seq
    ((cat F u v).hom ▷ D ≫ (concatIso F (concat u.seq v.seq) x.seq).hom)
  obtain ⟨f,hf,eq⟩ := H
  refine ⟨_,hf.links ?_ ?_,eq⟩
  · simp only [middlePair,merge]
    rw [Nat.add_comm e.1 s.1]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)
  · simp only [firstPair,merge]
    rw [Nat.add_comm e.1 s.1]
    exact chord_eq _ _ _ (by omega) (by omega) (by omega)

end Spelling
end CatLib.Frobenius.Disk
