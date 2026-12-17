/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:23:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMotion

/-! # Normality of the subgroup moving one packet -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ} {p q : S}
local notation "T" => bothEnds (S := S) n r
local notation "P" => orderedMoving (n := n) r 1 S

structure Gap (p q : S) : Prop where
  lt : p < q
  out : ∀ x, x ≤ p ∨ q ≤ x

def packetStep (n r : ℕ) (p q i : S) :=
  bothEnds n r i p * (bothEnds n r i q)⁻¹

def packet (n r : ℕ) (p q : S) : Subgroup (orderedMoving (n := n) r 1 S) :=
  Subgroup.closure (Set.range (packetStep n r p q))

local notation "D" => packetStep n r p q
local notation "N" => packet n r p q

theorem motion_mem (i : S) : D i ∈ N := Subgroup.subset_closure (Set.mem_range_self _)

def CyclicGap (p q : S) : Prop := Gap p q ∨ (q < p ∧ ∀ i, q ≤ i ∧ i ≤ p)

theorem CyclicGap.ne (g : CyclicGap p q) : p ≠ q :=
  g.elim (fun h => h.lt.ne) (fun h => h.1.ne.symm)

variable (ok : S ⊆ Finset.Icc 1 n) (cyc : CyclicGap p q)
include ok

private theorem unmoved {x y i : S} (a : Separated x y i p) (b : Separated x y i q) :
    T x y * D i * (T x y)⁻¹ ∈ N := by
  have c : Commute (T x y) (D i) := (commute_of_separated ok a).mul_right
    (commute_of_separated ok b).inv_right
  rw [c.eq,mul_inv_cancel_right]
  exact motion_mem _

private theorem crossing_wrap {x i y : S} (a : q < x) (b : x < i) (c : i < y) (d : y < p) :
    T x y * (T i p * (T i q)⁻¹) * (T x y)⁻¹ =
      (T x p * (T x q)⁻¹) * (T y p * (T y q)⁻¹)⁻¹ * (T i p * (T i q)⁻¹) *
        (T x p * (T x q)⁻¹)⁻¹ * (T y p * (T y q)⁻¹) := by
  have h : CyclicFive (T x y) (T i p) (T y q) (T x p) (T i q) := by
    rw [both_swap n r y q,both_swap n r i q]
    exact (sorted_five ok a b c d).rot
  apply h.ratios
  all_goals apply commute_of_separated ok
  all_goals unfold Separated; grind

include cyc

private theorem endpoint (x i : S) :
    T x p * D i * (T x p)⁻¹ ∈ N ∧ T x q * D i * (T x q)⁻¹ ∈ N := by
  have opt : Separated x p i q ∨ Separated x q i p := by
    unfold Separated
    rcases cyc with gap|⟨_,h⟩
    · have := gap.out x
      have := gap.out i
      have := gap.lt
      grind
    have := h x
    have := h i
    grind
  have a : D x * T x q = T x p := inv_mul_cancel_right _ _
  have b : (D x)⁻¹ * T x p = T x q := by rw [← a,inv_mul_cancel_left]
  rcases opt with h|h
  · have m : T x p * D i * (T x p)⁻¹ ∈ N :=
      unmoved ok (by unfold Separated; grind) h
    refine ⟨m,?_⟩
    rw [← b,mul_inv_rev,inv_inv,show ((D x)⁻¹*T x p)*D i*((T x p)⁻¹*D x) =
      (D x)⁻¹ * (T x p*D i*(T x p)⁻¹) * D x by group]
    exact (N).mul_mem ((N).mul_mem ((N).inv_mem (motion_mem _)) m) (motion_mem _)
  have m : T x q * D i * (T x q)⁻¹ ∈ N :=
    unmoved ok h (by unfold Separated; grind)
  refine ⟨?_,m⟩
  rw [← a,mul_inv_rev,show (D x*T x q)*D i*((T x q)⁻¹*(D x)⁻¹) =
    D x * (T x q*D i*(T x q)⁻¹) * (D x)⁻¹ by group]
  exact (N).mul_mem ((N).mul_mem (motion_mem _) m) ((N).inv_mem (motion_mem _))

theorem conjugate_next {x y : S} (xy : x < y) (i : S) :
    T x y * D i * (T x y)⁻¹ ∈ N := by
  by_cases a : x = p ∨ x = q ∨ y = p ∨ y = q
  · rcases a with a|a|a|a
    · rw [a,both_swap]; exact (endpoint ok cyc y i).1
    · rw [a,both_swap]; exact (endpoint ok cyc y i).2
    · rw [a]; exact (endpoint ok cyc x i).1
    rw [a]; exact (endpoint ok cyc x i).2
  by_cases s : Separated x y i p ∧ Separated x y i q
  · exact unmoved ok s.1 s.2
  have m (a b : S) : D a * (D b)⁻¹ * D i * (D a)⁻¹ * D b ∈ N :=
    (N).mul_mem ((N).mul_mem ((N).mul_mem ((N).mul_mem (motion_mem _)
      ((N).inv_mem (motion_mem _))) (motion_mem _)) ((N).inv_mem (motion_mem _))) (motion_mem _)
  unfold packetStep
  rcases cyc with gap|⟨_,h⟩
  case inr =>
    have := h x
    have := h y
    have := h i
    unfold Separated at s
    rw [crossing_wrap ok (show q < x by grind) (show x < i by grind) (show i < y by grind)
      (show y < p by grind)]
    exact m x y
  have o := gap.out x
  have t := gap.out i
  have u := gap.out y
  have l := gap.lt
  have h : (x < i ∧ i < y ∧ y < p ∧ p < q) ∨ (p < q ∧ q < x ∧ x < i ∧ i < y) ∨
      (i < x ∧ x < p ∧ p < q ∧ q < y) ∨ (x < p ∧ p < q ∧ q < y ∧ y < i) := by
    unfold Separated at s
    grind
  rcases h with h|h|h|h
  · rw [crossing_motion ok (.inl h)]; exact m x y
  · rw [crossing_motion ok (.inr (.inr (.inr h)))]; exact m x y
  · rw [both_swap n r x y,crossing_motion ok (.inr (.inl h))]; exact m y x
  rw [both_swap n r x y,crossing_motion ok (.inr (.inr (.inl h)))]; exact m y x

theorem packet_normal_next (hr : 0 < r) : (packet n r p q).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply generated
  intro x y xy
  rw [← both_lt xy]
  have closed : N ≤ (N).comap (MulAut.conj (T x y)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact conjugate_next ok cyc xy i
  have step (g : P) (hg : g ∈ N) : T x y * g * (T x y)⁻¹ ∈ N := closed hg
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨step g,fun h => ?_⟩
  have pow (k : ℕ) : T x y ^ (k+1) * g * (T x y ^ (k+1))⁻¹ ∈ N := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ' _ (k+1),mul_inv_rev]
      simpa only [mul_assoc] using step _ ih
  have e := pow (r-1)
  rwa [Nat.sub_add_cancel hr,both_period ok,inv_one,one_mul,mul_one] at e

omit cyc
variable (gap : Gap p q)
include gap

theorem conjugate_motion {x y : S} (xy : x < y) (i : S) :
    T x y * D i * (T x y)⁻¹ ∈ N := by
  exact conjugate_next ok (.inl gap) xy i

theorem packet_normal (hr : 0 < r) : (packet n r p q).Normal :=
  packet_normal_next ok (.inl gap) hr

end CatLib.Frobenius.External.Chord
