module

public import CatLib.FusionCategory.Frobenius.LongChord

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
  have zero (i j k : S) : F i j (v k) = 0 ↔ bothEnds n r i j ∈ fixesNegative b (x k) :=
    zero_iff b _ _
  have support (i j k : S) (a : k ≠ i) (c : k ≠ j) : F i j (v k) = 0 :=
    (zero _ _ _).mpr (hx k i j a.symm c.symm)
  have sees (i : S) {p q : S} (h : Gap p q) (a : p ≠ i) (c : q ≠ i) :
      ∃ j, (j = p ∨ j = q) ∧ F i j (v i) ≠ 0 := by
    by_contra! t
    apply bad
    apply packet_detect B b ok (by omega) hb hr irr h (x i)
    intro j
    by_cases e : j = i
    · subst j
      exact (fixesNegative b _).mul_mem ((zero _ _ _).mp (t p (.inl rfl)))
        ((fixesNegative b _).inv_mem ((zero _ _ _).mp (t q (.inr rfl))))
    exact (fixesNegative b _).mul_mem (hx i j p e a)
      ((fixesNegative b _).inv_mem (hx i j q e c))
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
    obtain ⟨j,hj,hit⟩ := sees i uw (by grind) (by grind)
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
  have exists_ext : ∃ j k m p q : S, Extension n r y j k m p q := by
    rcases hy with rfl|rfl
    · exact ⟨_,_,_,_,_,extension_right ok al lu.lt uw wd de.lt⟩
    · exact ⟨_,_,_,_,_,extension_left ok al.lt lu uw wd.lt de⟩
  obtain ⟨j,k,m,p,q,ext⟩ := exists_ext
  have pq := ext.packet
  have qp := pq.lt
  have my : m ≠ y := ext.middle.elim (fun h => h.lt.ne.symm) (fun h => h.lt.ne)
  have side : F y m (v y) = 0 := by
    have detect : DetectsPackets (send b) := detects_packets B hr ok (by omega) irr b hb bad
    have s : send b (bothEnds n r y m) = 1 := by
      rcases ext.middle with h|h
      · exact detect.side ok h
      rw [both_swap]; exact detect.side ok h
    have eq : homogeneous b (bothEnds n r y m) = homogeneous b 1 :=
      (same b).mpr (s.trans (map_one _).symm)
    simp only [F,delta,eq,map_one,sub_self,LinearMap.zero_apply]
  have jy : j ≠ y := ext.distinct
  have left : F y j (v y) ≠ 0 := by
    rcases ext.inner with h|h
    · obtain ⟨g,rfl|rfl,hg⟩ := sees y h my jy
      · exact (hg side).elim
      exact hg
    obtain ⟨g,rfl|rfl,hg⟩ := sees y h jy my
    · exact hg
    exact (hg side).elim
  have right := ext.long hr ok (by omega) irr b hb bad v support c rel ny left
  let pair (i : Bool) : S := if i then p else q
  have inj : Function.Injective pair := by
    intro i j
    cases i <;> cases j <;> simp [pair,qp.ne,qp.ne.symm]
  let I := ↥((Set.range pair)ᶜ)
  let t : I → S := Subtype.val
  have dis (i : I) : p ≠ t i ∧ q ≠ t i :=
    ⟨fun h => i.property ⟨true,h⟩,fun h => i.property ⟨false,h⟩⟩
  choose A ha hit using fun i : I => sees (t i) pq (dis i).1 (dis i).2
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
