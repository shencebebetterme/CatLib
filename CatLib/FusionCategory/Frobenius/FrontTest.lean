/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrontVector
public import CatLib.FusionCategory.Frobenius.BandGeneration

/-! # Pair detection on the complementary interval through infinity -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord
open ArcIndex AffineImage Module

theorem reverse_top (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) (u v p q : S) :
    reverseBand (strand n) u.val v.val p.val q.val ∈
      braidLift (⊤ : Subgroup (orderedMoving (n := n) r 1 S)) := by
  have h (a b : S) : chordTwist (strand n) a.val b.val ∈
      braidLift (⊤ : Subgroup (orderedMoving (n := n) r 1 S)) :=
    chord_lift _ ok (u := a) (v := b) trivial
  apply reverse_mem
  rintro x y (rfl|rfl) (rfl|rfl)
  · exact h u p
  · exact h u q
  · exact h v p
  exact h v q

theorem reverse_generate (K : Subgroup (GroupOn n)) {a c z : S}
    (ac : a < c) (cz : c ≤ z)
    (edges : ∀ u v : S, Gap u v → twist (strand n) u.val (v.val-u.val) ∈ K)
    (last : twist (strand n) a.val (z.val-a.val) ∈ K)
    (pairs : ∀ u v p q : S, c ≤ u → Gap u v → v ≤ p → (Gap p q ∨ p = z ∧ q = a) →
      reverseBand (strand n) u.val v.val p.val q.val ∈ K) :
    twist (strand n) a.val (c.val-a.val) ∈ K := by
  have inside (u q : S) (cu : c ≤ u) (uq : u ≤ q) (qz : q ≤ z) :
      twist (strand n) u.val (q.val-u.val) ∈ K := by
    apply interval_induction K (fun i => c ≤ i) (fun _ _ => le_trans) edges _ u q cu uq qz
    intro u v p q lo uv vp pq _ up vq mid
    have h := pairs u v p q lo uv vp (.inl pq)
    rw [reverseBand,bandRatio,bandRatio,chord_le (show v.val ≤ p.val from vp),
      chord_le (show u.val ≤ p.val from uv.lt.le.trans vp),
      chord_le (show v.val ≤ q.val from vp.trans pq.lt.le),
      chord_le (show u.val ≤ q.val from uv.lt.le.trans (vp.trans pq.lt.le)),
      K.mul_mem_cancel_left (K.inv_mem (K.mul_mem (K.inv_mem mid) up)),
      K.mul_mem_cancel_left (K.inv_mem vq)] at h
    exact h
  suffices ∀ u, c ≤ u → u ≤ z → twist (strand n) a.val (u.val-a.val) ∈ K from
    this c le_rfl cz
  intro u cu uz
  induction d : pos z-pos u using Nat.strong_induction_on generalizing u with
  | h d ih =>
    rcases uz.eq_or_lt with rfl|lt
    · exact last
    obtain ⟨v,uv,vz⟩ := next_gap lt
    have := uv.index
    have := (ArcIndex.le v z).mp vz
    have av := ih (pos z-pos v) (by omega) v (cu.trans uv.lt.le) vz rfl
    have h := pairs u v z a cu uv vz (.inr ⟨rfl,rfl⟩)
    have f := inside u z cu lt.le le_rfl
    have g := inside v z (cu.trans uv.lt.le) vz le_rfl
    rw [reverseBand,bandRatio,bandRatio,chord_le (show v.val ≤ z.val from vz),
      chord_le (show u.val ≤ z.val from lt.le),
      chord_ge (show a.val ≤ v.val from ac.le.trans (cu.trans uv.lt.le)),
      chord_ge (show a.val ≤ u.val from ac.le.trans cu),
      K.mul_mem_cancel_left (K.inv_mem (K.mul_mem (K.inv_mem g) f)),
      K.mul_mem_cancel_left (K.inv_mem av)] at h
    exact h

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)

theorem WindowWitness.front_test (w : WindowWitness B β x) (size : 6 ≤ S.card)
    {a c z : S} (ac : a < c) (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    {y : B × ℂ} (mem : y ∈ LinearMap.range (F a c)) (nz : y ≠ 0) :
    ∃ u v p q : S, c ≤ u ∧ Gap u v ∧ v ≤ p ∧ (Gap p q ∨ p = z ∧ q = a) ∧
      reverseBand (strand n) u.val v.val p.val q.val ∉ braidLift (stabilizes (homogeneous β) y) := by
  by_contra! bad
  let K := stabilizes (homogeneous β) y
  have fix (u v : S) (uv : Gap u v) : twist (strand n) u.val (v.val-u.val) ∈ braidLift K := by
    apply (twist_lift _ w.ok uv.lt).mpr
    exact sub_eq_zero.mp (show F u v y = 0 by rw [w.edge_zero uv,LinearMap.zero_apply])
  have az := ac.trans_le (ends c).2
  have last : twist (strand n) a.val (z.val-a.val) ∈ braidLift K := by
    apply (twist_lift _ w.ok az).mpr
    exact sub_eq_zero.mp (show F a z y = 0 by
      rw [w.rules.symm,w.side_next size (.inr ⟨az,ends⟩),LinearMap.zero_apply])
  have f : F a c y = 0 := sub_eq_zero.mpr ((twist_lift K w.ok ac).mp
    (reverse_generate (braidLift K) ac (ends c).2 fix last bad))
  obtain ⟨u,rfl⟩ := mem
  exact nz (w.rules.square a c u f)

end Chord
end CatLib.Frobenius.External
