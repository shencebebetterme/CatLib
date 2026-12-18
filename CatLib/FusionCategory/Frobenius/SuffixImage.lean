/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:17:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortRank

/-! # Short twists on the common fixed space of a suffix -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)
open ArcIndex

def suffix (S : Finset ℕ) (k : ℕ) : Set S := {i | k ≤ pos i}

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

private theorem suffix_fixed {k : ℕ} {z : S} {y : B × ℂ} (last : ∀ i : S, i ≤ z)
    (fix : ∀ u v p q : S, k ≤ pos u → Gap u v → v ≤ p → Gap p q →
        reverseBand (strand n) u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y)) :
    y ∈ markKernel β (suffix S k) := by
  let K := braidLift (stabilizes (homogeneous β) y)
  have edges (u v : S) (g : Gap u v) : twist (strand n) u.val (v.val-u.val) ∈ K := by
    apply (twist_lift _ w.ok g.lt).mpr
    exact sub_eq_zero.mp (show F u v y = 0 by rw [w.edge_zero g,LinearMap.zero_apply])
  have one (i j : S) (hi : k ≤ pos i) (l : i < j) : delta (homogeneous β) i j y = 0 := by
    apply sub_eq_zero.mpr
    exact (twist_lift (stabilizes (homogeneous β) y) w.ok l).mp (by
      apply interval_induction K (fun u => k ≤ pos u)
        (fun a b h g => h.trans ((ArcIndex.le a b).mp g)) edges _ i j hi l.le (last j)
      intro u v p q lo uv vp pq _ up vq mid
      have h : reverseBand (strand n) u.val v.val p.val q.val ∈ K := fix u v p q lo uv vp pq
      rw [reverseBand,bandRatio,bandRatio,chord_le (show v.val ≤ p.val from vp),
        chord_le (show u.val ≤ p.val from uv.lt.le.trans vp),
        chord_le (show v.val ≤ q.val from vp.trans pq.lt.le),
        chord_le (show u.val ≤ q.val from uv.lt.le.trans (vp.trans pq.lt.le)),
        K.mul_mem_cancel_left (K.inv_mem (K.mul_mem (K.inv_mem mid) up)),
        K.mul_mem_cancel_left (K.inv_mem vq)] at h
      exact h)
  intro i j hi hj
  rcases lt_trichotomy i j with l|e|l
  · exact one i j hi l
  · simp [delta,e,both_self]
  rw [w.rules.symm]
  exact one j i hj l

theorem first_suffix (size : 6 ≤ S.card) {a b c : S} (ab : Gap a b) (bc : Gap b c)
    (start : pos a = 0) {k : ℕ} (lo : 2 ≤ k) (hi : k < S.card) :
    k / 2 ≤ finrank ℂ ↥(LinearMap.range (F a c) ⊓ markKernel β (suffix S k)) := by
  let f := S.orderIsoOfFin rfl
  let z := f ⟨S.card-1,by omega⟩
  have hz : pos z = S.card-1 := congrArg Fin.val (f.symm_apply_apply _)
  have ends (u : S) : a ≤ u ∧ u ≤ z := by
    have := below u
    rw [ArcIndex.le,ArcIndex.le]
    omega
  have hc : pos c = 2 := by have := ab.index; have := bc.index; omega
  let g (i : Fin (k-1)) : S := if i.val + 2 < k then f ⟨i.val+2,by omega⟩ else z
  have val (i : Fin (k-1)) : pos (g i) = if i.val + 2 < k then i.val+2 else S.card-1 := by
    unfold g
    split
    · exact congrArg Fin.val (f.symm_apply_apply _)
    exact hz
  have inj : Function.Injective g := by
    intro i j eq
    have h := congrArg pos eq
    rw [val,val] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have count := w.front_count size (ab.lt.trans bc.lt) ends _
    (inf_le_left (b := markKernel β (suffix S k))) (Finset.univ.image g) (by
      intro i h
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      have ci : c ≤ g t := (ArcIndex.le _ _).mpr (by rw [val]; split <;> omega)
      obtain ⟨y,mem,nz,fix⟩ := w.opposite_vector ab bc ends ci
      refine ⟨y,⟨mem,w.suffix_fixed (fun u => (ends u).2) ?_⟩,nz,fix⟩
      intro u v p q hu uv vp pq
      have := uv.index
      have := pq.index
      have := below q
      have := (ArcIndex.le v p).mp vp
      apply fix u v p q ((ArcIndex.le _ _).mpr (by omega)) uv vp (.inl pq)
      all_goals rw [ne_eq,ArcIndex.eq,val]; split <;> omega)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at count
  omega

/-- Moving the short diagonal to the front leaves every chord in
the chosen suffix unchanged. -/
theorem suffix_image (size : 6 ≤ S.card) {b c d : S} (bc : Gap b c) (cd : Gap c d)
    {k : ℕ} (lo : pos d ≤ k) (hi : k < S.card) :
    k / 2 ≤ finrank ℂ ↥(LinearMap.range (F b d) ⊓ markKernel β (suffix S k)) := by
  induction e : pos b using Nat.strong_induction_on generalizing S with
  | h m ih =>
    have := bc.index
    have := cd.index
    by_cases z : pos b = 0
    · exact w.first_suffix size bc cd z (by omega) hi
    let f := S.orderIsoOfFin rfl
    let a := f ⟨pos b-1,by omega⟩
    have ha : pos a = pos b-1 := congrArg Fin.val (f.symm_apply_apply _)
    have ab : Gap a b := consecutive_pos (by omega)
    obtain ⟨p⟩ := rotate_three r w.ok ab bc cd
    let : FiniteDimensional ℂ (pull B (packetPull p.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
    obtain ⟨_,W⟩ := w.pull_witness p.ok p.size p.eq
    have step {u v : S} (g : Gap u v) : Gap (p.shift u) (p.shift v) :=
      consecutive_pos (by rw [p.position,p.position]; exact g.index)
    have rank := ih (pos (p.shift a)) (by rw [p.position]; omega) W
      (by rw [p.size]; exact size) (step ab) (step bc) (by rw [p.position]; omega)
      (by rwa [p.size]) rfl
    refine rank.trans (Submodule.finrank_mono ?_)
    intro y hy
    constructor
    · obtain ⟨u,h⟩ := hy.1
      change (homogeneous β (packetPull p.eq (bothEnds n r (p.shift a) (p.shift c))) - 1) u = y at h
      rw [p.moved] at h
      exact ⟨u,h⟩
    have one (i j : S) (hi : k ≤ pos i) (l : i < j) : delta (homogeneous β) i j y = 0 := by
      have di := (ArcIndex.le d i).mpr (lo.trans hi)
      have h := hy.2 (p.shift i) (p.shift j)
        (show k ≤ pos (p.shift i) by rwa [p.position])
        (show k ≤ pos (p.shift j) by rw [p.position]; exact hi.trans ((ArcIndex.le _ _).mp l.le))
      change (homogeneous β (packetPull p.eq (bothEnds n r (p.shift i) (p.shift j))) - 1) y = 0 at h
      rw [p.fixed i j l (.inr di) (.inr (di.trans l.le))] at h
      exact h
    intro i j hi hj
    rcases lt_trichotomy i j with l|e|l
    · exact one i j hi l
    · simp [delta,e,both_self]
    rw [w.rules.symm]
    exact one j i hj l

end WindowWitness
end CatLib.Frobenius.External.Chord
