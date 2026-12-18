/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:20:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SuffixGrowth

/-! # A quadratic boundary detection bound from nested fixed spaces -/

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

local notation "T" => bothEnds (S := S) n r
local notation "K" => markKernel β

/-- Twice the lower bound for the homogeneous fixed space after
omitting the first k marks. -/
def suffixBound (k : ℕ) := (k/2)*(k/2+5) + 4*(k%2)

/-- Minimum possible rank of an undetected class from the suffix argument. -/
def quadraticRank (s : ℕ) := suffixBound (s-3) / 2 + (s-1)/2 - 1

/-- Closed form of the threshold, including the correction for odd s. -/
theorem quadraticRank_eq (s : ℕ) (size : 6 ≤ s) :
    8 * quadraticRank s + 24 =
      s^2 + 6*s + (s%2)*(2*s-9) := by
  let m := (s-3)/2
  have even : m*(m+5) = 2*(m*(m+5)/2) := by
    obtain ⟨n,hn⟩ : ∃ n : ℕ, m*(m+5) = 2*n := by
      rcases Nat.even_or_odd m with ⟨k,h⟩|⟨k,h⟩
      · exact ⟨k*(m+5),by rw [h]; ring⟩
      exact ⟨m*(k+3),by rw [h]; ring⟩
    omega
  have eq : 8 * quadraticRank s + 24 =
      4*(m*(m+5)) + 16*((s-3)%2) + 8*((s-1)/2) + 16 := by
    unfold quadraticRank suffixBound
    unfold m at *
    omega
  rw [eq]
  rcases (show s = 2*m+3 ∨ s = 2*m+4 by unfold m; omega) with h|h
  · rw [show (s-3)%2 = 0 by omega,show (s-1)/2 = m+1 by omega,
      show s%2 = 1 by omega,show 2*s-9 = 4*m-3 by omega,h]
    have := show 4*m-3+3 = 4*m by omega
    ring_nf
    omega
  rw [show (s-3)%2 = 1 by omega,show (s-1)/2 = m+1 by omega,
    show s%2 = 0 by omega,h]
  ring

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem suffix_count (size : 6 ≤ S.card) {k : ℕ} (lo : 2 ≤ k) (hi : k+3 ≤ S.card) :
    suffixBound k ≤ 2 * finrank ℂ (K (suffix S k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 3
    · let f := S.orderIsoOfFin rfl
      let a := f ⟨k,by omega⟩
      have ha : pos a = k := congrArg Fin.val (f.symm_apply_apply _)
      have eq : segment a (S.card-k-1) = suffix S k := by
        ext i
        change idx a i ≤ S.card-k-1 ↔ k ≤ pos i
        have := below i
        unfold ArcIndex.idx
        split
        · next h => have := (ArcIndex.le _ _).mp h; omega
        next h => have := mt (ArcIndex.le _ _).mpr h; omega
      have h := w.arc_count size a (k := S.card-k-1) (by omega) (by omega)
      rw [eq] at h
      rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl <;> norm_num [suffixBound] <;> omega
    have prev := ih (k-2) (by omega) (by omega) (by omega)
    have step := w.suffix_step size (k := k) (by omega) hi
    have eq : suffixBound k = suffixBound (k-2) + 2 * (k/2 + 2) := by
      unfold suffixBound
      rw [show k/2 = (k-2)/2 + 1 by omega,show k%2 = (k-2)%2 by omega]
      ring
    omega

/-- A short twist at the end fixes the common kernel of the last three marks. -/
theorem last_fixed (size : 6 ≤ S.card) {a b c : S} (ab : Gap a b) (bc : Gap b c)
    (last : pos c + 1 = S.card) :
    suffixBound (S.card-3) ≤ 2 * (finrank ℂ (LinearMap.ker (B.ρ (T a c) - 1)) + 1) := by
  have ha : pos a = S.card-3 := by have := ab.index; have := bc.index; omega
  have zero : F a c (x b,1) = 0 := w.support a c b ab.lt.ne.symm bc.lt.ne
  have lin (u : B) : F a c (u,0) = ((B.ρ (T a c) - 1) u,0) := by
    change (B.ρ _ u - (0 : ℂ) • β _,(0 : ℂ)) - (u,0) = (B.ρ _ u - u,0)
    simp
  have rank := imageDim_eq zero lin
  unfold imageDim at rank
  have dim := LinearMap.finrank_range_add_finrank_ker (B.ρ (T a c) - 1)
  have sum := LinearMap.finrank_range_add_finrank_ker (F a c)
  rw [finrank_prod,finrank_self] at sum
  have kernel := Submodule.finrank_mono
    (show K (suffix S (S.card-3)) ≤ LinearMap.ker (F a c) from
      fun _ h => h a c ha.ge (show S.card-3 ≤ pos c by omega))
  have count := w.suffix_count size (k := S.card-3) (by omega) (by omega)
  omega

/-- Slide the packet immediately following a short diagonal to its
front. This moves the right endpoint strictly to the right, preserving
the represented twist. -/
theorem short_fixed (size : 6 ≤ S.card) {a b c : S} (ab : Gap a b) (bc : Gap b c) :
    suffixBound (S.card-3) ≤ 2 * (finrank ℂ (LinearMap.ker (B.ρ (T a c) - 1)) + 1) := by
  induction e : n - c.val using Nat.strong_induction_on generalizing S with
  | h k ih =>
    have := below c
    by_cases last : pos c + 1 = S.card
    · exact w.last_fixed size ab bc last
    let f := S.orderIsoOfFin rfl
    let d := f ⟨pos c+1,by omega⟩
    have hd : pos d = pos c+1 := congrArg Fin.val (f.symm_apply_apply _)
    have cd : Gap c d := consecutive_pos hd.symm
    let m := d.val-c.val
    have x₁ : a.val < b.val := ab.lt
    have x₂ : b.val < c.val := bc.lt
    have x₃ : c.val < d.val := cd.lt
    have dm : c.val+m = d.val := by omega
    have dn := (Finset.mem_Icc.mp (w.ok d.property)).2
    obtain ⟨D⟩ := front_packet (i := c.val) (c := a.val) (m := m) r w.ok a.property c.property
      (dm.symm ▸ d.property) (by omega) (by omega) (by rw [dm]; exact fun u hu => cd.out ⟨u,hu⟩)
    let g (u : S) (au : a ≤ u) (uc : u ≤ c) : D.marks :=
      ⟨u.val+m,(D.mem _).mpr (.inr ⟨Nat.add_le_add_right au _,Nat.add_le_add_right uc _,
        by rw [Nat.add_sub_cancel]; exact u.property⟩)⟩
    have gap {u v : S} (au : a ≤ u) (uv : Gap u v) (vc : v ≤ c) :
        Gap (g u au (uv.lt.le.trans vc)) (g v (au.trans uv.lt.le) vc) := by
      have h : u.val < v.val := uv.lt
      have h' : a.val ≤ u.val := au
      have h'' : v.val ≤ c.val := vc
      refine ⟨show u.val+m < v.val+m by omega,fun q => ?_⟩
      change q.val ≤ u.val+m ∨ v.val+m ≤ q.val
      rcases (D.mem _).mp q.property with h|h
      · omega
      have : q.val-m ≤ u.val ∨ v.val ≤ q.val-m := uv.out ⟨_,h.2.2⟩
      omega
    have ac := ab.lt.trans bc.lt
    let A := g a le_rfl ac.le
    let C := g c ac.le le_rfl
    have lt : A < C := show a.val+m < c.val+m by omega
    have cn : C.val ≤ n := show c.val+m ≤ n by omega
    have move := packetPull_twist D.eq ac lt (by omega) cn (by
      change MulAut.conj _ _ = twist _ (a.val+m) (c.val+m-(a.val+m))
      rw [put_inside (strand_artin n) le_rfl (show a.val ≤ c.val from ac.le) le_rfl
        (show c.val+m ≤ n by omega),Nat.add_sub_add_right])
    let : FiniteDimensional ℂ (pull B (packetPull D.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
    obtain ⟨_,W⟩ := w.pull_witness D.ok D.size D.eq
    have bound := ih (n-C.val) (by change n-(c.val+m) < k; omega) W
      (by rw [D.size]; exact size) (gap le_rfl ab bc.lt.le) (gap ab.lt.le bc le_rfl) rfl
    rw [← move,← D.size]
    exact bound

/-- Stop at the last three marks. The short twist there is trivial on
the remaining common kernel, so its full rank can be added once. -/
theorem quadratic_rank (size : 6 ≤ S.card) : quadraticRank S.card ≤ finrank ℂ B := by
  let f := S.orderIsoOfFin rfl
  let a := f ⟨S.card-3,by omega⟩
  let b := f ⟨S.card-2,by omega⟩
  let c := f ⟨S.card-1,by omega⟩
  have ha : pos a = S.card-3 := congrArg Fin.val (f.symm_apply_apply _)
  have hb : pos b = S.card-2 := congrArg Fin.val (f.symm_apply_apply _)
  have hc : pos c = S.card-1 := congrArg Fin.val (f.symm_apply_apply _)
  have ab : Gap a b := consecutive_pos (by omega)
  have bc : Gap b c := consecutive_pos (by omega)
  have rank := w.short_rank size ab bc
  unfold imageDim at rank
  have fixed := w.short_fixed size ab bc
  have dim := LinearMap.finrank_range_add_finrank_ker (B.ρ (T a c) - 1)
  unfold quadraticRank
  omega

end WindowWitness

/-- One short twist with too few fixed directions suffices in every rank. -/
theorem joint_of_short_fixed (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation) {a m b : S} (am : Gap a m) (mb : Gap m b)
    (small : 2 * (finrank ℂ (LinearMap.ker (B.ρ (T a b) - 1)) + 1) < suffixBound (S.card-3)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq γ hγ
  by_contra bad
  choose y hy using omitted C γ ok (by omega) hγ
  have w : WindowWitness C γ y := ⟨hr,ok,by omega,irr,hγ,bad,hy⟩
  let U := LinearMap.ker (C.ρ (T a b) - 1)
  let f : U →ₗ[ℂ] LinearMap.ker (B.ρ (T a b) - 1) :=
    (i.comp U.subtype).codRestrict _ (by
      rintro ⟨u,hu⟩
      change B.ρ _ (i u) - i u = 0
      rw [← eq,← map_sub,show C.ρ _ u - u = 0 from hu,map_zero])
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  have := LinearMap.finrank_le_finrank_of_injective fi
  have := w.short_fixed size am mb
  unfold U at *
  omega

end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_quadratic {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d < Chord.quadraticRank S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.quadratic_rank size
  omega

end CatLib.Frobenius.External
