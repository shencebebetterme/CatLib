/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:58:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RotateSix
public import CatLib.FusionCategory.Frobenius.SharpBoundary
public import CatLib.FusionCategory.Frobenius.SixBoundary

/-! # Excluding rank six on six marks by changing packet order

The first rotation sends the second short diagonal to the first
position while preserving the fourth. The next rotation does the
same for the third, second and fifth positions. Opposite diagonals
must agree on the rank-one test in all three orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)

namespace WindowWitness
variable (w : WindowWitness B β x)
include w


theorem six_strict (size : S.card = 6) : 7 ≤ finrank ℂ B := by
  have low := w.six_rank size
  by_contra! lt
  have dim : finrank ℂ B = 6 := by omega
  obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef⟩ := six_marks size.ge
  have df := de.lt.trans ef.lt
  have ae := ((ab.lt.trans bc.lt).trans cd.lt).trans de.lt
  have h := w.six_pattern size dim a b c d e f ab.lt bc.lt cd.lt de.lt ef.lt
  have one : Thin (B.ρ (T b d) - 1) ↔ Thin (B.ρ (T d f) - 1) := by
    obtain ⟨p⟩ := rotate_three r w.ok ab bc cd
    have t := (w.pull_pattern size dim p.ok (p.size.trans size) p.eq _ _ _ _ _ _
      (p.mono ab.lt) (p.mono bc.lt) (p.mono cd.lt) (p.mono de.lt) (p.mono ef.lt)).1
    rwa [MonoidHom.comp_apply,MonoidHom.comp_apply,p.moved,
      p.fixed d f df (.inr le_rfl) (.inr df.le)] at t
  have two : Thin (B.ρ (T c e) - 1) ↔ Thin (B.ρ (T e a) - 1) := by
    obtain ⟨p⟩ := rotate_three r w.ok bc cd de
    have t := (w.pull_pattern size dim p.ok (p.size.trans size) p.eq _ _ _ _ _ _
      (p.mono ab.lt) (p.mono bc.lt) (p.mono cd.lt) (p.mono de.lt) (p.mono ef.lt)).2.1
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,p.moved,both_swap n r (p.shift e),
      p.fixed a e ae (.inl ab.lt.le) (.inr le_rfl),both_swap n r a e] at t
    exact t
  have mid : Thin (B.ρ (T b d) - 1) :=
    h.2.2.2.elim (h.1.trans one.symm).mp fun t => t.elim id (two.trans h.2.1.symm).mp
  have first := h.1.mpr (one.mp mid)
  exact w.thin_neighbors ab bc cd ((w.thin_linear _ _).mpr first) ((w.thin_linear _ _).mpr mid)

theorem boundary_count (size : 6 ≤ S.card) : 2 * S.card ≤ finrank ℂ B + 5 := by
  rcases size.eq_or_lt with e|lt
  · have := w.six_strict e.symm
    omega
  exact w.strict_interval_count lt

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_rank_six {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 6 ≤ 2 * S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.boundary_count size
  omega

end CatLib.Frobenius.External
