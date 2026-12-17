/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:25:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrontPacket

/-! # Vectors supported on packets after the first short diagonal -/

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

theorem braidLift_back {a : GroupOn n} (e : orderedMoving r a S = orderedMoving r 1 T)
    (K : Subgroup (orderedMoving (n := n) r 1 S)) {g : GroupOn n}
    (h : MulAut.conj a g ∈ braidLift (K.comap (packetPull e))) : g ∈ braidLift K := by
  obtain ⟨b,hb,eq⟩ := h
  obtain ⟨t,ht,y⟩ := hb
  have v : (packetPull e t).val = projection r _ (reorderPure a⁻¹ b) := by
    change reorder r a⁻¹ t.val = _
    rw [show t.val = projection r _ b from y]
    rfl
  have z := (braidLift_iff K v).mpr ht
  have k : (reorderPure a⁻¹ b).val = g := by
    change MulAut.conj a⁻¹ b.val = g
    rw [show b.val = MulAut.conj a g from eq,map_inv]
    exact MulEquiv.symm_apply_apply _ _
  rwa [k] at z

theorem chord_lift (K : Subgroup (orderedMoving (n := n) r 1 S)) (ok : S ⊆ Finset.Icc 1 n)
    {u v : S} (h : bothEnds n r u v ∈ K) : chordTwist (strand n) u.val v.val ∈ braidLift K := by
  rcases lt_trichotomy u v with uv|e|vu
  · rw [chord_le (show u.val ≤ v.val from uv.le)]
    exact (twist_lift _ ok uv).mpr h
  · simp [e,chordTwist,twist]
  rw [chord_ge (show v.val ≤ u.val from vu.le)]
  rw [both_swap] at h
  exact (twist_lift _ ok vu).mpr h

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)

theorem WindowWitness.after_start (w : WindowWitness B β x) {a b c : S}
    (ab : Gap a b) (bc : Gap b c) :
    ∃ y ∈ LinearMap.range (F a c), y ≠ 0 ∧
      ∀ u v : S, c < u → (v = a ∨ c < v) → F u v y = 0 := by
  refine ⟨_,⟨(x c,1),rfl⟩,(w.short ab bc).2,?_⟩
  intro u v cu h
  have ac := ab.lt.trans bc.lt
  have comm : Commute (F u v) (F a c) :=
    (((commute_of_separated w.ok (show Separated u v a c by unfold Separated; grind)).map
      (homogeneous β)).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  rw [← End.mul_apply,comm.eq,End.mul_apply,w.support u v c cu.ne (by grind),map_zero]

theorem WindowWitness.front_vector (w : WindowWitness B β x)
    {a b c t z i k : S} (ab : Gap a b) (bc : Gap b c) (tz : t ≤ z)
    (ci : c ≤ i) (ik : Gap i k) (kt : k ≤ t) :
    ∃ y ∈ LinearMap.range (F a c) ⊓ LinearMap.ker (F a t), y ≠ 0 ∧
      ∀ u v p q : S, c ≤ u → Gap u v → v ≤ p → (Gap p q ∨ p = z ∧ q = a) → i ≠ u → i ≠ p →
        reverseBand (strand n) u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y) := by
  let m := k.val - i.val
  have ik' : i.val < k.val := ik.lt
  have kt' : k.val ≤ t.val := kt
  have mk : i.val+m = k.val := by omega
  have pos : 0 < m := by omega
  have tn := (Finset.mem_Icc.mp (w.ok t.property)).2
  have a₁ : a.val < b.val := ab.lt
  have b₁ : b.val < c.val := bc.lt
  have c₁ : c.val ≤ i.val := ci
  have z₁ : t.val ≤ z.val := tz
  obtain ⟨D⟩ := front_packet (i := i.val) (c := c.val) (m := m) r w.ok c.property i.property
    (mk.symm ▸ k.property) pos c₁ (by rw [mk]; exact fun u h => ik.out ⟨u,h⟩)
  let A : D.marks := ⟨a.val,(D.mem _).mpr (.inl ⟨.inl (by omega),a.property⟩)⟩
  let M : D.marks := ⟨b.val,(D.mem _).mpr (.inl ⟨.inl b₁.le,b.property⟩)⟩
  let C : D.marks := ⟨c.val,(D.mem _).mpr (.inl ⟨.inl le_rfl,c.property⟩)⟩
  let E : D.marks := ⟨t.val,(D.mem _).mpr (.inl ⟨.inr (by omega),t.property⟩)⟩
  have am : Gap A M := by
    refine ⟨a₁,fun u => ?_⟩
    rcases (D.mem _).mp u.property with h|h
    · exact ab.out ⟨u.val,h.2⟩
    exact .inr (show b.val ≤ u.val by omega)
  have mc : Gap M C := by
    refine ⟨b₁,fun u => ?_⟩
    rcases (D.mem _).mp u.property with h|h
    · exact bc.out ⟨u.val,h.2⟩
    exact .inr (show c.val ≤ u.val by omega)
  let : FiniteDimensional ℂ (pull B (packetPull D.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
  obtain ⟨y,W⟩ := w.pull_witness D.ok D.size D.eq
  let γ := restrict β (packetPull D.eq)
  have hit (u : S) (v : D.marks) (e : v.val = u.val) (l : a < u) (h : u.val ≤ c.val ∨ k.val ≤ u.val) :
      delta (homogeneous γ) A v = F a u := by
    have uv : A < v := show a.val < v.val by rw [e]; exact l
    change homogeneous β (packetPull D.eq (bothEnds n r A v)) - 1 = homogeneous β _ - 1
    have d := (Finset.mem_Icc.mp (w.ok u.property)).2
    rw [packetPull_twist D.eq l uv d (by omega) (by
      rw [e]
      exact put_fixed (strand_artin n) c₁ (by omega) d (.inl (by omega)) (by omega))]
  obtain ⟨u,hu,nz,fix⟩ := W.after_start am mc
  rw [hit c C rfl (ab.lt.trans bc.lt) (.inl le_rfl)] at hu
  refine ⟨u,⟨hu,?_⟩,nz,?_⟩
  · have f := fix E A (show c.val < t.val by omega) (.inl rfl)
    rw [W.rules.symm,hit t E rfl (show a.val < t.val by omega) (.inr kt')] at f
    exact f
  intro s v p q cs sv vp pq ns np
  have q' : q.val < c.val → q.val = a.val ∨ c.val ≤ q.val := by
    rcases pq with g|g
    · have l : c ≤ q := ((cs.trans sv.lt.le).trans vp).trans g.lt.le
      exact fun _ => .inr l
    exact fun _ => .inl (congrArg Subtype.val g.2)
  apply braidLift_back D.eq
  refine D.skip w.ok c₁ (by omega) _ ?_ s.property v.property p.property q.property cs
    sv.lt.le vp (by rw [mk]; exact ik.outside sv ns) ?_
  · intro l hl h hh cl e
    let L : D.marks := ⟨l,hl⟩
    let H : D.marks := ⟨h,hh⟩
    have f : H = A ∨ C < H := by
      rcases e with ⟨rfl,g⟩|g
      · exact .inl (Subtype.ext ((q' g).resolve_right (not_le.mpr g)))
      exact .inr (show c.val < h by omega)
    apply chord_lift _ D.ok (u := L) (v := H)
    exact sub_eq_zero.mp (fix L H (show c.val < l by omega) f)
  rw [mk]
  rcases pq with g|⟨rfl,rfl⟩
  · rcases ik.outside g np with h|h
    · exact .inl ⟨g.lt.le,h⟩
    exact .inr ⟨h,.inr (show k ≤ q from le_trans (show k ≤ p from h) g.lt.le)⟩
  exact .inr ⟨by omega,.inl (by omega)⟩

end Chord
end CatLib.Frobenius.External
