/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 10:49:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlidePacket

/-! # The extra dimension for an odd number of active marks -/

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

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

/-- In a putative counterexample below the parity bound, each short twist
acts nontrivially on the outer image. There is only one packet to spare
in the two-support count. -/
theorem band_budget (size : 7 ≤ S.card)
    (low : finrank ℂ B + 11 < 3*S.card + S.card%2)
    {a b c t z : S} (ab : Gap a b) (bc : Gap b c) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    2 * imageDim (F a t) + 1 ≤ S.card := by
  have := w.front_rank (by omega) ab bc tz ends
  have := w.pair_image (by omega) a t c
  omega

/-- Two identical kernels for the first two pairs would cost a dimension
while omitting only the second packet. The next two pairs cannot then
both act nontrivially. -/
theorem first_distinct (size : 7 ≤ S.card)
    (low : finrank ℂ B + 11 < 3*S.card + S.card%2)
    {a b c d t z : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    LinearMap.range (F a t) ⊓ LinearMap.ker (F a c) ≠
      LinearMap.range (F a t) ⊓ LinearMap.ker (F b d) := by
  have := outer_spacing ab bc tz ends
  have := cd.index
  obtain ⟨e,de,et⟩ := next_gap ((ArcIndex.lt d t).mpr (by omega))
  obtain ⟨f,ef,ft⟩ := next_gap ((ArcIndex.lt e t).mpr (by have := de.index; omega))
  let L := LinearMap.range (F a t)
  let U := L ⊓ LinearMap.ker (F a c)
  let V := U ⊓ LinearMap.ker (F c e)
  let W := U ⊓ LinearMap.ker (F d f)
  have h := ab.lt
  have j := bc.lt
  have k := cd.lt
  have m := de.lt
  have ct := k.le.trans (m.le.trans et)
  have at' := (h.trans j).trans_le ct
  have small : 2 * finrank ℂ L + 1 ≤ S.card := w.band_budget size low ab bc tz ends
  have act {u v p : S} (uv : Gap u v) (vp : Gap v p) (pt : p ≤ t) :
      ¬ L ≤ LinearMap.ker (F u p) :=
    fun h => (not_le.mpr low) (w.inactive_any (by omega) tz ends uv vp pt h)
  intro eq
  have keep (i : S) (ib : i ≠ b) (y) (hy : y ∈ L)
      (fix : ∀ u v p : S, Gap u v → Gap v p → p ≤ t → i ≠ u → i ≠ v → F u p y = 0) : y ∈ U := by
    by_cases ia : i = a
    · unfold U L
      rw [eq]
      exact ⟨hy,fix _ _ _ bc cd (m.le.trans et) ib (by grind)⟩
    exact ⟨hy,fix _ _ _ ab bc ct ia ib⟩
  have drop {u v p : S} (uv : Gap u v) (vp : Gap v p) (pt : p ≤ t) (bu : b < u) :
      U ⊓ LinearMap.ker (F u p) < U := by
    refine lt_iff_le_not_ge.mpr ⟨inf_le_left,fun le => ?_⟩
    have lt := Submodule.finrank_lt_finrank_of_lt
      (show L ⊓ LinearMap.ker (F u p) < L from
        lt_iff_le_not_ge.mpr ⟨inf_le_left,fun g => act uv vp pt (g.trans inf_le_right)⟩)
    have count := w.band_omit (by omega) at' tz ends ∅ (L ⊓ LinearMap.ker (F u p))
      inf_le_left (by
        intro i _ y hy fix
        by_cases ib : i = b
        · exact ⟨hy,fix _ _ _ uv vp pt (by grind) (by have := uv.lt; grind)⟩
        exact ⟨hy,(le (keep i ib y hy fix)).2⟩)
    rw [Finset.card_empty] at count
    omega
  have hu := Submodule.finrank_lt_finrank_of_lt (show U < L from
    lt_iff_le_not_ge.mpr ⟨inf_le_left,fun g => act ab bc ct (g.trans inf_le_right)⟩)
  have hv : finrank ℂ V < finrank ℂ U := Submodule.finrank_lt_finrank_of_lt (drop cd de et j)
  have hw : finrank ℂ W < finrank ℂ U := Submodule.finrank_lt_finrank_of_lt (drop de ef ft (j.trans k))
  have count := w.band_omit (by omega) at' tz ends {b,c,d,e} (V ⊓ W)
    (inf_le_left.trans (inf_le_left.trans inf_le_left)) (by
      intro i hi y hy fix
      simp at hi
      have h := keep i hi.1 y hy fix
      exact ⟨⟨h,fix _ _ _ cd de et hi.2.1 hi.2.2.1⟩,
        ⟨h,fix _ _ _ de ef ft hi.2.2.1 hi.2.2.2⟩⟩)
  have := Finset.card_insert_le b ({c,d,e} : Finset S)
  have : ({c,d,e} : Finset S).card ≤ 3 := Finset.card_le_three
  have ev : V ⊓ W = V := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have ew : V ⊓ W = W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  have final := w.band_omit (by omega) at' tz ends {b,d} V (inf_le_left.trans inf_le_left) (by
    intro i hi y hy fix
    simp at hi
    have h := keep i hi.1 y hy fix
    by_cases ic : i = c
    · rw [← ev,ew]
      exact ⟨h,fix _ _ _ de ef ft hi.2 (by grind)⟩
    exact ⟨h,fix _ _ _ cd de et ic hi.2⟩)
  have : ({b,d} : Finset S).card ≤ 2 := Finset.card_le_two
  omega

omit w in
private theorem pair_drop {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {L U W : Submodule ℂ V} (u : U < L) (v : W < L) (ne : U ≠ W) :
    finrank ℂ ↥(U ⊓ W) + 2 ≤ finrank ℂ L := by
  have := Submodule.finrank_lt_finrank_of_lt u
  have := Submodule.finrank_lt_finrank_of_lt v
  by_contra! h
  have a : U ⊓ W = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have b : U ⊓ W = W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact ne (a.symm.trans b)

/-- Three consecutive pairs use four packets, so their common kernel has
codimension at most two at the proposed bound. Sliding the first packet
shows that either adjacent pair of equations already costs two dimensions.
Thus only the middle two packets have to be omitted, a contradiction. -/
theorem parity_bands (size : 6 ≤ S.card) : 3*S.card + S.card%2 ≤ finrank ℂ B + 11 := by
  have := w.strict_bands size
  by_contra! low
  have high : 7 ≤ S.card := by omega
  obtain ⟨a,b,c,t,z,ab,bc,ct,tz,ends⟩ := five_outer size
  obtain ⟨d,cd,dt⟩ := next_gap ct
  have ld : d < t := (ArcIndex.lt d t).mpr (by
    have := outer_spacing ab bc tz ends
    have := cd.index
    omega)
  obtain ⟨e,de,et⟩ := next_gap ld
  let L := LinearMap.range (F a t)
  let U := L ⊓ LinearMap.ker (F a c)
  let V := L ⊓ LinearMap.ker (F b d)
  let W := L ⊓ LinearMap.ker (F c e)
  have at' := (ab.lt.trans bc.lt).trans ct
  have small : 2 * finrank ℂ L + 1 ≤ S.card := w.band_budget high low ab bc tz ends
  have drop {u v p : S} (uv : Gap u v) (vp : Gap v p) (pt : p ≤ t) :
      L ⊓ LinearMap.ker (F u p) < L :=
    lt_iff_le_not_ge.mpr ⟨inf_le_left,fun g => (not_le.mpr low)
      (w.inactive_any size tz ends uv vp pt (g.trans inf_le_right))⟩
  have left : finrank ℂ ↥(U ⊓ V) + 2 ≤ finrank ℂ L :=
    pair_drop (drop ab bc ct.le) (drop bc cd dt) (w.first_distinct high low ab bc cd tz ends)
  have right : finrank ℂ ↥(V ⊓ W) + 2 ≤ finrank ℂ L := by
    apply pair_drop (drop bc cd dt) (drop cd de et)
    obtain ⟨p⟩ := slide_packet r w.ok ab (bc.lt.trans ct).le tz ends
    let : FiniteDimensional ℂ (pull B (packetPull p.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
    obtain ⟨_,w'⟩ := w.pull_witness p.ok p.size p.eq
    have bd := bc.lt.trans cd.lt
    have ne := w'.first_distinct (by rw [p.size]; exact high) (by rw [p.size]; exact low)
      (p.next le_rfl bc ct.le) (p.next bc.lt.le cd dt) (p.next bd.le de et) p.gap p.ends
    let D (u v : p.marks) := homogeneous β (packetPull p.eq (bothEnds n r u v)) - 1
    change LinearMap.range (D (p.shift b) p.last) ⊓ LinearMap.ker (D (p.shift b) (p.shift d)) ≠
      LinearMap.range (D (p.shift b) p.last) ⊓ LinearMap.ker (D (p.shift c) (p.shift e)) at ne
    unfold D at ne
    rw [p.outer,p.inner b d le_rfl bd dt,p.inner c e bc.lt.le (cd.lt.trans de.lt) et] at ne
    exact ne
  let K := (U ⊓ V) ⊓ (V ⊓ W)
  have sub : K ≤ L := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have count := w.band_omit size at' tz ends {a,b,c,d} K sub (by
    intro i hi y hy fix
    simp at hi
    have v : y ∈ V := ⟨hy,fix _ _ _ bc cd dt hi.2.1 hi.2.2.1⟩
    exact ⟨⟨⟨hy,fix _ _ _ ab bc ct.le hi.1 hi.2.1⟩,v⟩,
      ⟨v,⟨hy,fix _ _ _ cd de et hi.2.2.1 hi.2.2.2⟩⟩⟩)
  have := Finset.card_insert_le a ({b,c,d} : Finset S)
  have : ({b,c,d} : Finset S).card ≤ 3 := Finset.card_le_three
  have kl : K = U ⊓ V := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have kr : K = V ⊓ W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  have final := w.band_omit size at' tz ends {b,c} K sub (by
    intro i hi y hy fix
    simp at hi
    have v : y ∈ V := ⟨hy,fix _ _ _ bc cd dt hi.1 hi.2⟩
    by_cases ia : i = a
    · rw [kr]
      exact ⟨v,⟨hy,fix _ _ _ cd de et hi.2 (by have := ab.lt; have := bc.lt; have := cd.lt; grind)⟩⟩
    rw [kl]
    exact ⟨⟨hy,fix _ _ _ ab bc ct.le ia hi.1⟩,v⟩)
  have : ({b,c} : Finset S).card ≤ 2 := Finset.card_le_two
  rw [kl] at final
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_parity_bands {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 11 < 3*S.card + S.card%2) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.parity_bands size
  omega

end CatLib.Frobenius.External
