/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:01:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WindowWitness

/-! # Boundary detection for at least two more active marks than the rank

A relation among the homogeneous local primitives must meet the middle
pair of six consecutive marks. The short diagonal there and its extension
give two extra vectors, contradicting the rank bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}

theorem six_marks (size : 6 ≤ S.card) :
    ∃ a l u w d e : S, Gap a l ∧ Gap l u ∧ Gap u w ∧ Gap w d ∧ Gap d e := by
  let f := S.orderIsoOfFin rfl
  let t : Fin 6 → S := f ∘ Fin.castLE size
  have gap (i j : Fin 6) (h : i.val+1 = j.val) : Gap (t i) (t j) := by
    refine ⟨f.strictMono (show Fin.castLE size i < Fin.castLE size j by
      simp only [Fin.lt_def,Fin.val_castLE]; omega),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := f.surjective x
    exact (show k ≤ Fin.castLE size i ∨ Fin.castLE size j ≤ k by
      simp only [Fin.le_def,Fin.val_castLE]; omega).imp
      (fun e => f.monotone e) (fun e => f.monotone e)
  exact ⟨_,_,_,_,_,_,gap 0 1 rfl,gap 1 2 rfl,gap 2 3 rfl,gap 3 4 rfl,gap 4 5 rfl⟩

theorem packet_chain (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (rank : finrank ℂ B + 2 ≤ S.card) (irr : B.ρ.IsIrreducible) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  choose x hx using omitted B b ok (by omega) hb
  let v (i : S) : B × ℂ := (x i,1)
  let F := delta (homogeneous b)
  have data : WindowWitness B b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have support (i j k : S) (a : k ≠ i) (c : k ≠ j) : F i j (v k) = 0 :=
    data.support _ _ _ a c
  have dep : ¬ LinearIndependent ℂ v := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Fintype.card_coe,finrank_prod,finrank_self] at le
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,rel,i,hi⟩ := dep
  obtain ⟨a,l,u,w,d,e,al,lu,uw,wd,de⟩ := six_marks size
  have mid : ∃ y, (y = u ∨ y = w) ∧ c y ≠ 0 := by
    by_cases k : i = u ∨ i = w
    · exact ⟨i,k,hi⟩
    obtain ⟨j,hj,hit⟩ := data.reaches i uw (by grind) (by grind)
    refine ⟨j,hj,fun h => ?_⟩
    have z := congrArg (F i j) rel
    rw [map_sum,map_zero,Finset.sum_eq_single i,map_smul] at z
    · exact smul_ne_zero hi hit z
    · intro m _ hm
      by_cases g : m = j
      · rw [g,h,zero_smul,map_zero]
      rw [map_smul,support _ _ _ hm g,smul_zero]
    simp
  obtain ⟨y,hy,ny⟩ := mid
  have exists_ext : ∃ j k m p q : S, Extension n r y j k m p q ∧ F y j (v y) ≠ 0 := by
    rcases hy with rfl|rfl
    · exact ⟨_,_,_,_,_,extension_right ok al lu.lt uw wd de.lt,(data.short uw wd).1⟩
    refine ⟨_,_,_,_,_,extension_left ok al.lt lu uw wd.lt de,?_⟩
    unfold F
    rw [data.rules.symm]
    exact (data.short lu uw).2
  obtain ⟨j,k,m,p,q,ext,left⟩ := exists_ext
  have pq := ext.packet
  have qp := pq.ne
  have right := ext.long hr ok (by omega) irr b hb bad v support c rel ny left
  let pair (i : Bool) : S := if i then p else q
  have inj : Function.Injective pair := by
    intro i j
    cases i <;> cases j <;> simp [pair,qp,qp.symm]
  let I := ↥((Set.range pair)ᶜ)
  let t : I → S := Subtype.val
  have dis (i : I) : p ≠ t i ∧ q ≠ t i :=
    ⟨fun h => i.property ⟨true,h⟩,fun h => i.property ⟨false,h⟩⟩
  choose A ha hit using fun i : I => data.reaches_next (t i) pq (dis i).1 (dis i).2
  have off (i) : A i ∉ Set.range t := by
    rintro ⟨m,h⟩
    exact (ha i).elim (fun e => (dis m).1 (h.trans e).symm) (fun e => (dis m).2 (h.trans e).symm)
  have mem (g : S) (h : ∀ i, i = p ∨ i = q → i ≠ g) : g ∈ (Set.range pair)ᶜ := by
    rintro ⟨i,hi⟩
    exact h (pair i) (by cases i <;> simp [pair]) hi
  let J : I := ⟨j,mem j (fun i hi => (ext.out i hi).2.1)⟩
  let Y : I := ⟨y,mem y (fun i hi => (ext.out i hi).1)⟩
  let K : I := ⟨k,mem k (fun i hi => (ext.out i hi).2.2)⟩
  have commute (i j k m : S) (h : Separated i j k m) : Commute (F i j) (F k m) :=
    (((commute_of_separated ok h).map (homogeneous b)).sub_left (Commute.one_left _)).sub_right
      (Commute.one_right _)
  have h₂ : Commute (F k (A K)) (F y j) := commute _ _ _ _ (ext.far _ (ha K))
  have bound := chain_rank support (laws ok (homogeneous b) hr) t Subtype.val_injective
    A off hit J Y K (fun h => ext.apart (congrArg t h)) left right h₂ c rel ny
  have card : Fintype.card I = S.card - 2 := by
    unfold I
    rw [Fintype.card_compl_set,Set.card_range_of_injective inj,Fintype.card_bool,Fintype.card_coe]
  rw [card,finrank_prod,finrank_self] at bound
  omega

end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module

theorem boundary_chain {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 2 ≤ S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub
  exact Chord.packet_chain C hr ok size (by omega) irr

end CatLib.Frobenius.External
