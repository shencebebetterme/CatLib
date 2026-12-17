/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:16:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BandVector
public import CatLib.FusionCategory.Frobenius.SharpBoundary

/-! # The individual packets and pair twists generate the interval twist -/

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

theorem consecutive_pos {u v : S} (h : pos u + 1 = pos v) : Gap u v :=
  ⟨(ArcIndex.lt _ _).mpr (by omega),fun t => by rw [ArcIndex.le,ArcIndex.le]; omega⟩

theorem next_gap {u v : S} (h : u < v) : ∃ w : S, Gap u w ∧ w ≤ v := by
  have d := below v
  rw [ArcIndex.lt] at h
  let f := S.orderIsoOfFin rfl
  let w := f ⟨pos u+1,by omega⟩
  have e : pos w = pos u+1 := congrArg Fin.val (f.symm_apply_apply _)
  exact ⟨w,consecutive_pos e.symm,(ArcIndex.le w v).mpr (by omega)⟩

theorem interval_induction (K : Subgroup (GroupOn n)) {t : S} (P : S → Prop)
    (upward : ∀ a b, P a → a ≤ b → P b)
    (edges : ∀ u v : S, Gap u v → twist (strand n) u.val (v.val-u.val) ∈ K)
    (step : ∀ u v p q : S, P u → Gap u v → v ≤ p → Gap p q → q ≤ t →
      twist (strand n) u.val (p.val-u.val) ∈ K → twist (strand n) v.val (q.val-v.val) ∈ K →
      twist (strand n) v.val (p.val-v.val) ∈ K → twist (strand n) u.val (q.val-u.val) ∈ K)
    (u q : S) (hu : P u) (uq : u ≤ q) (qt : q ≤ t) :
    twist (strand n) u.val (q.val-u.val) ∈ K := by
  induction d : pos q-pos u using Nat.strong_induction_on generalizing u q with
  | h d ih =>
    rcases uq.eq_or_lt with rfl|lt
    · simp [twist]
    obtain ⟨v,uv,vq⟩ := next_gap lt
    rcases vq.eq_or_lt with rfl|l
    · exact edges u v uv
    have h := (ArcIndex.lt v q).mp l
    have := below q
    let f := S.orderIsoOfFin rfl
    let p := f ⟨pos q-1,by omega⟩
    have hp : pos p = pos q-1 := congrArg Fin.val (f.symm_apply_apply _)
    have pq : Gap p q := consecutive_pos (by omega)
    have vp : v ≤ p := (ArcIndex.le _ _).mpr (by omega)
    have := uv.index
    have hv := upward u v hu uv.lt.le
    have up := ih (pos p-pos u) (by omega) u p hu (uv.lt.le.trans vp) (pq.lt.le.trans qt) rfl
    have vq := ih (pos q-pos v) (by omega) v q hv l.le qt rfl
    have mid := ih (pos p-pos v) (by omega) v p hv vp (pq.lt.le.trans qt) rfl
    exact step u v p q hu uv vp pq qt up vq mid

theorem bands_generate (K : Subgroup (GroupOn n)) {t : S}
    (edges : ∀ u v : S, Gap u v → twist (strand n) u.val (v.val-u.val) ∈ K)
    (pairs : ∀ u v p q : S, Gap u v → v ≤ p → Gap p q → q ≤ t → band n u.val v.val p.val q.val ∈ K)
    (u q : S) (uq : u ≤ q) (qt : q ≤ t) :
    twist (strand n) u.val (q.val-u.val) ∈ K := by
  apply interval_induction K (fun _ => True) (by simp) edges _ u q trivial uq qt
  intro u v p q _ uv vp pq qt up vq mid
  have z := pairs u v p q uv vp pq qt
  rw [band_eq (show u.val ≤ v.val from uv.lt.le) (show v.val ≤ p.val from vp)
    (show p.val ≤ q.val from pq.lt.le)] at z
  rwa [K.mul_mem_cancel_right mid,K.mul_mem_cancel_right (K.inv_mem vq),
    K.mul_mem_cancel_left (K.inv_mem up)] at z

theorem band_in_top (r : ℕ) (ok : S ⊆ Finset.Icc 1 n)
    {u v p q : S} (uv : Gap u v) (vp : v ≤ p) (pq : Gap p q) :
    band n u.val v.val p.val q.val ∈ braidLift (⊤ : Subgroup (orderedMoving (n := n) r 1 S)) := by
  apply band_mem _ uv.lt.le vp pq.lt.le
  have h (a b : S) (ab : a ≤ b) : twist (strand n) a.val (b.val-a.val) ∈
      braidLift (⊤ : Subgroup (orderedMoving (n := n) r 1 S)) := by
    rcases ab.eq_or_lt with rfl|l
    · simp [twist]
    exact (twist_lift _ ok l).mpr trivial
  rintro x y (rfl|rfl) (rfl|rfl)
  · exact h u p (uv.lt.le.trans vp)
  · exact h u q (uv.lt.le.trans (vp.trans pq.lt.le))
  · exact h v p vp
  exact h v q (vp.trans pq.lt.le)

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)

theorem WindowWitness.band_test (w : WindowWitness B β x) {a t : S} (at' : a < t)
    {y : B × ℂ} (mem : y ∈ LinearMap.range (F a t)) (nz : y ≠ 0) :
    ∃ u v p q : S, Gap u v ∧ v ≤ p ∧ Gap p q ∧ q ≤ t ∧
      band n u.val v.val p.val q.val ∉ braidLift (stabilizes (homogeneous β) y) := by
  by_contra! bad
  let K := stabilizes (homogeneous β) y
  have fix (u v : S) (uv : Gap u v) : twist (strand n) u.val (v.val-u.val) ∈ braidLift K := by
    apply (twist_lift _ w.ok uv.lt).mpr
    exact sub_eq_zero.mp (show F u v y = 0 by rw [w.edge_zero uv,LinearMap.zero_apply])
  have z : F a t y = 0 := sub_eq_zero.mpr
    ((twist_lift K w.ok at').mp (bands_generate (braidLift K) fix bad a t at'.le le_rfl))
  obtain ⟨u,rfl⟩ := mem
  exact nz (w.rules.square a t u z)

end Chord
end CatLib.Frobenius.External
