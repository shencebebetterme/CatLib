/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:15:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BandLift

/-! # A vector for each packet in the image of the outer twist difference -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord
open AffineImage Module

theorem Gap.outside {i k u v : S} (ik : Gap i k) (uv : Gap u v) (ne : i ≠ u) :
    v.val ≤ i.val ∨ k.val ≤ u.val := by
  have h : v ≤ i ∨ k ≤ u := by
    have := uv.out i
    have := ik.out u
    grind
  exact h

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)

theorem WindowWitness.band_vector (w : WindowWitness B β x) (size : 6 ≤ S.card)
    {a t z i k : S} (at' : a < t) (tz : Gap t z) (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    (ik : Gap i k) (kt : k ≤ t) :
    ∃ y ∈ LinearMap.range (F a t), y ≠ 0 ∧
      ∀ u v p q : S, Gap u v → v ≤ p → Gap p q → q ≤ t → i ≠ u → i ≠ p →
        band n u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y) := by
  let m := k.val - i.val
  let j := t.val - m
  have ik' : i.val < k.val := ik.lt
  have kt' : k.val ≤ t.val := kt
  have mk : i.val+m = k.val := by omega
  have mt : j+m = t.val := by omega
  have ij : i.val ≤ j := by omega
  have tn := (Finset.mem_Icc.mp (w.ok t.property)).2
  obtain ⟨D⟩ := insert_packet (i := i.val) (j := j) (m := m) r w.ok i.property
    (mk.symm ▸ k.property) (mt.symm ▸ t.property) (by omega) ij
    (by rw [mk]; exact fun u h => ik.out ⟨u,h⟩)
  have early : a.val ≤ i.val := (ends i).1
  have late : t.val < z.val := tz.lt
  let A : D.marks := ⟨a.val,(D.mem _).mpr (.inl ⟨.inl early,a.property⟩)⟩
  let E : D.marks := ⟨t.val,(D.mem _).mpr (.inl ⟨.inr mt.le,t.property⟩)⟩
  let Z : D.marks := ⟨z.val,(D.mem _).mpr (.inl ⟨.inr (by omega),z.property⟩)⟩
  have ez : Gap E Z := by
    refine ⟨late,fun u => ?_⟩
    rcases (D.mem _).mp u.property with h|h
    · exact tz.out ⟨u.val,h.2⟩
    exact .inl (show u.val ≤ t.val by omega)
  have za : ∀ u : D.marks, A ≤ u ∧ u ≤ Z := by
    intro u
    rcases (D.mem _).mp u.property with h|h
    · exact ends ⟨u.val,h.2⟩
    exact (show a.val ≤ u.val ∧ u.val ≤ z.val by omega)
  let e := moving_inverse D.eq
  let C := pull B (packetPull e)
  let : FiniteDimensional ℂ C := inferInstanceAs (FiniteDimensional ℂ B)
  obtain ⟨y,W⟩ := w.pull_witness D.ok D.size e
  have hit : packetPull e (bothEnds n r A E) = bothEnds n r a t := by
    refine packetPull_twist e at' (show A < E from at') tn tn ?_
    have fixed := put_fixed (strand_artin n) ij (show j+m ≤ n by omega) tn
      (.inl early) (.inr mt.le)
    rw [map_inv]
    exact (MulEquiv.symm_apply_eq _).mpr fixed.symm
  obtain ⟨u,⟨y',hy⟩,nz,fix⟩ := W.before_end (by rw [D.size]; exact size) ez
    (.inr ⟨show A < Z from at'.trans tz.lt,za⟩)
  refine ⟨u,⟨y',?_⟩,nz,?_⟩
  · rw [show F a t = delta (homogeneous (restrict β (packetPull e))) A E by
      change homogeneous β (bothEnds n r a t) - 1 =
        homogeneous β (packetPull e (bothEnds n r A E)) - 1
      rw [hit]]
    exact hy
  intro s v p q sv vp pq qt ns np
  refine D.skip ij (by omega) _ ?_ s.property v.property p.property q.property
    sv.lt.le vp pq.lt.le (by rw [mt]; exact qt) ?_ ?_
  · intro b hb c hc bc cj
    rcases bc.eq_or_lt with rfl|lt
    · simp [twist]
    let b' : D.marks := ⟨b,hb⟩
    let c' : D.marks := ⟨c,hc⟩
    apply (pull_lift D.eq _ D.ok (show b' < c' from lt)).mpr
    exact sub_eq_zero.mp (fix b' c' lt (show c < t.val by omega) (za b').1)
  · rw [mk]; exact ik.outside sv ns
  rw [mk]; exact ik.outside pq np

end Chord
end CatLib.Frobenius.External
