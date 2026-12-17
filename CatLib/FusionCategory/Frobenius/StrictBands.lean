/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:34:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MatchingBands

/-! # Strict boundary rank bound by rotating three consecutive packets -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)

open ArcIndex

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem first_linear (size : 6 ≤ S.card) {a b c z : S} (ab : Gap a b) (bc : Gap b c)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    S.card ≤ 2 * imageDim (B.ρ (T a c) - 1) + 2 := by
  have zero : F a c (x b,1) = 0 := w.support a c b ab.lt.ne.symm bc.lt.ne
  have lin (u : B) : F a c (u,0) = ((B.ρ (T a c) - 1) u,0) := by
    change (B.ρ _ u - (0 : ℂ) • β _,(0 : ℂ)) - (u,0) = (B.ρ _ u - u,0)
    simp
  rw [← imageDim_eq zero lin]
  exact w.first_rank size ab bc ends

theorem inactive_first (size : 6 ≤ S.card) {a b c t z : S} (ab : Gap a b) (bc : Gap b c)
    (ct : c < t) (tz : Gap t z) (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    (fix : LinearMap.range (F a t) ≤ LinearMap.ker (F a c)) :
    3*S.card + S.card%2 ≤ finrank ℂ B + 11 := by
  have le : LinearMap.range (F a c) ≤ LinearMap.ker (F a t) := by
    rintro _ ⟨u,rfl⟩
    change F a t (F a c u) = 0
    rw [← End.mul_apply,(w.rules.touch a t c).eq]
    exact fix (show F a t u ∈ LinearMap.range (F a t) from ⟨u,rfl⟩)
  have h := w.pair_image size a t c
  rw [inf_eq_left.mpr le] at h
  have := w.first_rank size ab bc ends
  have := w.outer_image size ((ab.lt.trans bc.lt).trans ct) tz ends
  unfold imageDim at *
  omega

theorem inactive_second (size : 6 ≤ S.card) {a b c d t z : S}
    (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (dt : d ≤ t) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    (fix : LinearMap.range (F a t) ≤ LinearMap.ker (F b d)) :
    3*S.card + S.card%2 ≤ finrank ℂ B + 11 := by
  obtain ⟨p⟩ := rotate_three r w.ok ab bc cd
  let : FiniteDimensional ℂ (pull B (packetPull p.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
  obtain ⟨_,W⟩ := w.pull_witness p.ok p.size p.eq
  have onto := ((Fintype.bijective_iff_injective_and_card p.shift).mpr
    ⟨p.mono.injective,by rw [Fintype.card_coe,Fintype.card_coe,p.size]⟩).2
  have shift {i j : S} (g : Gap i j) : Gap (p.shift i) (p.shift j) := by
    refine ⟨p.mono g.lt,fun u => ?_⟩
    obtain ⟨v,rfl⟩ := onto u
    exact (g.out v).imp (fun h => p.mono.monotone h) (fun h => p.mono.monotone h)
  have ct := cd.lt.trans_le dt
  have h := W.inactive_first (by rw [p.size]; exact size) (shift ab) (shift bc)
    (p.mono ct) (shift tz) (by
      intro u
      obtain ⟨v,rfl⟩ := onto u
      exact ⟨p.mono.monotone (ends v).1,p.mono.monotone (ends v).2⟩) (by
      change LinearMap.range (homogeneous β (packetPull p.eq (bothEnds n r (p.shift a) (p.shift t))) - 1) ≤
        LinearMap.ker (homogeneous β (packetPull p.eq (bothEnds n r (p.shift a) (p.shift c))) - 1)
      rw [p.moved,p.fixed a t ((ab.lt.trans bc.lt).trans ct) (.inl le_rfl) (.inr dt)]
      exact fix)
  rw [p.size] at h
  exact h

theorem strict_bands (size : 6 ≤ S.card) : 3*S.card ≤ finrank ℂ B + 11 := by
  obtain ⟨a,b,c,t,z,ab,bc,ct,tz,ends⟩ := five_outer size
  obtain ⟨d,cd,dt⟩ := next_gap ct
  by_contra! low
  have small : 2 * imageDim (F a t) + 2 ≤ S.card := by
    have := w.front_rank size ab bc tz ends
    have := w.pair_image size a t c
    omega
  rcases w.matching size ab bc cd dt tz ends small with h|h
  · have := w.inactive_first size ab bc ct tz ends h
    omega
  have := w.inactive_second size ab bc cd dt tz ends h
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_double_bands {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 11 < 3*S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.strict_bands size
  omega

end CatLib.Frobenius.External
