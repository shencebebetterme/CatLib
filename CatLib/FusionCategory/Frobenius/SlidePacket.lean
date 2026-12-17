/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 10:47:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrictBands

/-! # Sliding the first packet past an interval of consecutive packets -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}

/-- Move the packet between a and b to just before t. Every interval in
[b,t] shifts to the left, while the enclosing twist is unchanged. -/
structure Slide (n r : ℕ) {S : Finset ℕ} (a b t z : S) where
  marks : Finset ℕ
  ok : marks ⊆ Finset.Icc 1 n
  size : marks.card = S.card
  braid : GroupOn n
  eq : orderedMoving r braid S = orderedMoving r 1 marks
  shift : S → marks
  last : marks
  ends : ∀ u : marks, shift b ≤ u ∧ u ≤ shift z
  gap : Gap last (shift z)
  early : ∀ u, b ≤ u → u ≤ t → shift u ≤ last
  next : ∀ {u v}, b ≤ u → Gap u v → v ≤ t → Gap (shift u) (shift v)
  outer : packetPull eq (bothEnds n r (shift b) last) = bothEnds n r a t
  inner : ∀ u v, b ≤ u → u < v → v ≤ t →
    packetPull eq (bothEnds n r (shift u) (shift v)) = bothEnds n r u v

theorem slide_packet (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) {a b t z : S}
    (ab : Gap a b) (bt : b ≤ t) (tz : Gap t z) (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    Nonempty (Slide n r a b t z) := by
  let m := b.val - a.val
  let j := t.val - m
  have h : a.val < b.val := ab.lt
  have k : b.val ≤ t.val := bt
  have l : t.val < z.val := tz.lt
  have tn := (Finset.mem_Icc.mp (ok t.property)).2
  have mb : a.val + m = b.val := by omega
  have mt : j + m = t.val := by omega
  obtain ⟨D⟩ := insert_packet (i := a.val) (j := j) (m := m) r ok a.property
    (mb.symm ▸ b.property) (mt.symm ▸ t.property) (by omega) (by omega)
    (by rw [mb]; exact fun u hu => ab.out ⟨u,hu⟩)
  let T : D.marks := ⟨t.val,(D.mem _).mpr (.inl ⟨.inr mt.le,t.property⟩)⟩
  let f (u : S) := if b ≤ u ∧ u ≤ t then u.val-m else u.val
  have mem (u : S) : f u ∈ D.marks := by
    unfold f
    rw [D.mem]
    split
    · next g =>
        have ub : b.val ≤ u.val := g.1
        have ut : u.val ≤ t.val := g.2
        exact .inr ⟨by omega,by omega,by rw [Nat.sub_add_cancel (by omega)]; exact u.property⟩
    next g =>
      have out : u.val ≤ a.val ∨ t.val ≤ u.val := by
        rcases ab.out u with p|p
        · exact .inl p
        exact .inr (le_of_not_ge fun q => g ⟨p,q⟩)
      exact .inl ⟨by omega,u.property⟩
  let g (u : S) : D.marks := ⟨f u,mem u⟩
  have val (u) (bu : b ≤ u) (ut : u ≤ t) : (g u).val + m = u.val := by
    have : b.val ≤ u.val := bu
    change f u + m = _
    unfold f
    rw [ite_eq_left ⟨bu,ut⟩,Nat.sub_add_cancel (by omega)]
  have ga : (g b).val = a.val := by have := val b le_rfl bt; omega
  have gz : (g z).val = z.val := by simp [g,f,tz.lt.not_ge]
  have ge (u : D.marks) : a.val ≤ u.val ∧ u.val ≤ z.val := by
    rcases (D.mem _).mp u.property with y|y
    · exact ends ⟨u.val,y.2⟩
    exact ⟨y.1,by omega⟩
  have mono {u v} (bu : b ≤ u) (uv : u < v) (vt : v ≤ t) : g u < g v := by
    have := val u bu (uv.le.trans vt)
    have := val v (bu.trans uv.le) vt
    have : u.val < v.val := uv
    change (g u).val < (g v).val
    omega
  let e := moving_inverse D.eq
  refine ⟨⟨D.marks,D.ok,D.size,_,e,g,T,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u
    change (g b).val ≤ u.val ∧ u.val ≤ (g z).val
    rw [ga,gz]
    exact ge u
  · refine ⟨show t.val < (g z).val by omega,fun u => ?_⟩
    change u.val ≤ t.val ∨ (g z).val ≤ u.val
    rw [gz]
    rcases (D.mem _).mp u.property with y|y
    · exact tz.out ⟨u.val,y.2⟩
    omega
  · intro u bu ut
    have := val u bu ut
    have : u.val ≤ t.val := ut
    change (g u).val ≤ t.val
    omega
  · intro u v bu uv vt
    have := val u bu (uv.lt.le.trans vt)
    have := val v (bu.trans uv.lt.le) vt
    refine ⟨mono bu uv.lt vt,fun w => ?_⟩
    change w.val ≤ (g u).val ∨ (g v).val ≤ w.val
    rcases (D.mem _).mp w.property with y|y
    · have := ge (g u)
      have : v.val ≤ t.val := vt
      omega
    have : w.val+m ≤ u.val ∨ v.val ≤ w.val+m := uv.out ⟨_,y.2.2⟩
    omega
  · refine packetPull_twist e (ab.lt.trans_le bt)
      (show (g b).val < t.val by omega) tn tn ?_
    rw [ga,map_inv]
    exact (MulEquiv.symm_apply_eq _).mpr
      (put_fixed (strand_artin n) (by omega) (by omega) tn (.inl le_rfl) (.inr mt.le)).symm
  intro u v bu uv vt
  have hu := val u bu (uv.le.trans vt)
  have hv := val v (bu.trans uv.le) vt
  have lt : (g u).val < (g v).val := mono bu uv vt
  have hi : v.val ≤ t.val := vt
  refine packetPull_twist e uv (mono bu uv vt) (by omega) (by omega) ?_
  rw [map_inv]
  apply (MulEquiv.symm_apply_eq _).mpr
  rw [put_inside (strand_artin n) (ge _).1 lt.le (by omega) (by omega),hu,
    show (g v).val - (g u).val = v.val-u.val by omega]

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)
open ArcIndex

theorem Slide.position {a b t z : S} (p : Slide n r a b t z)
    {i : S} (bi : b ≤ i) (it : i ≤ t) : pos (p.shift i) ≤ pos i - pos b := by
  induction k : pos i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    rcases bi.eq_or_lt with rfl|l
    · let u := p.marks.orderIsoOfFin rfl
      have hz := below (p.shift b)
      let y := u ⟨0,by omega⟩
      have hy : pos y = 0 := congrArg Fin.val (u.symm_apply_apply _)
      have := (ArcIndex.le _ _).mp (p.ends y).1
      omega
    have lt := (ArcIndex.lt _ _).mp l
    have := below i
    let v := S.orderIsoOfFin rfl
    let j := v ⟨pos i-1,by omega⟩
    have hj : pos j = pos i-1 := congrArg Fin.val (v.symm_apply_apply _)
    have bj := (ArcIndex.le b j).mpr (by omega)
    have ji : Gap j i := consecutive_pos (by omega)
    have := (p.next bj ji it).index
    have := ih (pos j) (by omega) bj (ji.lt.le.trans it) rfl
    omega

theorem outer_spacing {a b c t z : S} (ab : Gap a b) (bc : Gap b c) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) : pos c + S.card = pos t + 4 := by
  have := ab.index
  have := bc.index
  have := tz.index
  have := below z
  let g := S.orderIsoOfFin rfl
  let y := g ⟨S.card-1,by have := below a; omega⟩
  let u := g ⟨0,by have := below a; omega⟩
  have : pos y = S.card-1 := congrArg Fin.val (g.symm_apply_apply _)
  have : pos u = 0 := congrArg Fin.val (g.symm_apply_apply _)
  have := (ArcIndex.le _ _).mp (ends u).1
  have := (ArcIndex.le _ _).mp (ends y).2
  omega

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

/-- Move each preceding packet to the end, so that the two specified
packets come first. Inactivity then gives the sum of the two full ranks. -/
theorem inactive_any (size : 6 ≤ S.card) {a t z i j k : S}
    (tz : Gap t z) (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    (ij : Gap i j) (jk : Gap j k) (kt : k ≤ t)
    (fix : LinearMap.range (F a t) ≤ LinearMap.ker (F i k)) :
    3*S.card + S.card%2 ≤ finrank ℂ B + 11 := by
  induction h : pos i using Nat.strong_induction_on generalizing S with
  | h m ih =>
    rcases (ends i).1.eq_or_lt with e|lt
    · subst i
      have ct := (ArcIndex.lt k t).mpr (by have := outer_spacing ij jk tz ends; omega)
      exact w.inactive_first size ij jk ct tz ends fix
    obtain ⟨b,ab,bi⟩ := next_gap lt
    have bj := bi.trans ij.lt.le
    have bk := bj.trans jk.lt.le
    obtain ⟨p⟩ := slide_packet r w.ok ab (bk.trans kt) tz ends
    let : FiniteDimensional ℂ (pull B (packetPull p.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
    obtain ⟨_,W⟩ := w.pull_witness p.ok p.size p.eq
    have less : pos (p.shift i) < m := by
      have := ab.index
      have := p.position bi ((ij.lt.trans jk.lt).le.trans kt)
      have := (ArcIndex.le _ _).mp bi
      omega
    have result := ih _ less W (by rw [p.size]; exact size) p.gap p.ends
      (p.next bi ij (jk.lt.le.trans kt)) (p.next bj jk kt) (p.early _ bk kt) (by
        change LinearMap.range (homogeneous β (packetPull p.eq
          (bothEnds n r (p.shift b) p.last)) - 1) ≤ LinearMap.ker
          (homogeneous β (packetPull p.eq (bothEnds n r (p.shift i) (p.shift k))) - 1)
        rw [p.outer,p.inner i k bi (ij.lt.trans jk.lt) kt]
        exact fix) rfl
    rw [p.size] at result
    exact result

end WindowWitness
end CatLib.Frobenius.External.Chord
