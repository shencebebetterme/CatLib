/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:23:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BandRatio
public import CatLib.FusionCategory.Frobenius.BandVector

/-! # Bring a packet to the front and keep track of all other pairs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord

structure FrontPacket (n r : ℕ) (S : Finset ℕ) (c i m : ℕ) where
  marks : Finset ℕ
  ok : marks ⊆ Finset.Icc 1 n
  size : marks.card = S.card
  mem : ∀ u, u ∈ marks ↔ ((u ≤ c ∨ i+m ≤ u) ∧ u ∈ S) ∨ (c+m ≤ u ∧ u ≤ i+m ∧ u-m ∈ S)
  eq : orderedMoving r (Disk.Intervals.put (strand n) c i m) S = orderedMoving r 1 marks

variable {c i m : ℕ}

theorem front_packet (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) (hc : c ∈ S) (hi : i ∈ S)
    (hm : i+m ∈ S) (pos : 0 < m) (le : c ≤ i) (gap : ∀ u ∈ S, u ≤ i ∨ i+m ≤ u) :
    Nonempty (FrontPacket n r S c i m) := by
  let T := (Finset.Icc 1 n).filter fun u =>
    ((u ≤ c ∨ i+m ≤ u) ∧ u ∈ S) ∨ (c+m ≤ u ∧ u ≤ i+m ∧ u-m ∈ S)
  have valid : T ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have h (u) : u ∈ T ↔ ((u ≤ c ∨ i+m ≤ u) ∧ u ∈ S) ∨ (c+m ≤ u ∧ u ≤ i+m ∧ u-m ∈ S) := by
    unfold T
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp ?_
    rintro (e|e)
    · exact ok e.2
    have := Finset.mem_Icc.mp (ok hm)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨D⟩ := insert_packet (i := c) (j := i) (m := m) r valid
    ((h _).mpr (.inl ⟨.inl le_rfl,hc⟩))
    ((h _).mpr (.inr ⟨le_rfl,by omega,by simpa using hc⟩))
    ((h _).mpr (.inl ⟨.inr le_rfl,hm⟩)) pos le (by
      intro u hu
      rcases (h u).mp hu with ⟨a,_⟩|a <;> omega)
  have same : D.marks = S := by
    ext u
    rw [D.mem,h,h,Nat.add_sub_cancel]
    have g := gap u
    clear * - pos le g hi hm
    grind
  exact ⟨⟨T,valid,D.size.symm.trans (congrArg Finset.card same),h,by rw [← same]; exact D.eq⟩⟩

theorem reverse_mem (K : Subgroup (GroupOn n)) {u v p q : ℕ}
    (h : ∀ x y, (x = u ∨ x = v) → (y = p ∨ y = q) → chordTwist (strand n) x y ∈ K) :
    reverseBand (strand n) u v p q ∈ K :=
  K.mul_mem (K.inv_mem (K.mul_mem (K.inv_mem (h v p (.inr rfl) (.inl rfl)))
    (h u p (.inl rfl) (.inl rfl)))) (K.mul_mem (K.inv_mem (h v q (.inr rfl) (.inr rfl))) (h u q (.inl rfl) (.inr rfl)))

theorem FrontPacket.skip (D : FrontPacket n r S c i m)
    (ok : S ⊆ Finset.Icc 1 n) (le : c ≤ i) (hi : i+m ≤ n)
    (K : Subgroup (GroupOn n)) {u v p q : ℕ}
    (keep : ∀ x ∈ D.marks, ∀ y ∈ D.marks, c+m ≤ x → (y = q ∧ y < c ∨ c+m ≤ y) →
      chordTwist (strand n) x y ∈ K)
    (hu : u ∈ S) (hv : v ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (start : c ≤ u) (a : u ≤ v) (b : v ≤ p)
    (left : v ≤ i ∨ i+m ≤ u) (right : (p ≤ q ∧ q ≤ i) ∨ (i+m ≤ p ∧ (q < c ∨ i+m ≤ q))) :
    MulAut.conj (Disk.Intervals.put (strand n) c i m) (reverseBand (strand n) u v p q) ∈ K := by
  have bound (x : ℕ) (h : x ∈ S) := (Finset.mem_Icc.mp (ok h)).2
  have shift (x : ℕ) (h : x ∈ S) (a : c ≤ x) (b : x ≤ i) : x+m ∈ D.marks :=
    (D.mem _).mpr (.inr ⟨by omega,by omega,by simpa using h⟩)
  have same (x : ℕ) (h : x ∈ S) (a : x < c ∨ i+m ≤ x) : x ∈ D.marks :=
    (D.mem _).mpr (.inl ⟨by omega,h⟩)
  have H := strand_artin n
  by_cases e : i+m ≤ u
  · have fixed (x y) (hx : x ∈ S) (hy : y ∈ S) (tx : i+m ≤ x) (ty : y = q ∧ y < c ∨ i+m ≤ y) :
        MulAut.conj (Disk.Intervals.put (strand n) c i m) (chordTwist (strand n) x y) ∈ K := by
      rw [put_chord H hi le (bound x hx) (bound y hy) (.inr tx) (by omega)]
      exact keep _ (same x hx (.inr tx)) _ (same y hy (by omega)) (by omega) (by omega)
    apply reverse_mem (K.comap (MulAut.conj (Disk.Intervals.put (strand n) c i m)).toMonoidHom)
    rintro x y (rfl|rfl) (rfl|rfl) <;> apply fixed _ _ (by assumption) (by assumption) <;> omega
  rcases right with t|t
  · have inside (x y) (hx : x ∈ S) (hy : y ∈ S) (tx : c ≤ x) (xy : x ≤ y) (ty : y ≤ i) :
        MulAut.conj (Disk.Intervals.put (strand n) c i m) (chordTwist (strand n) x y) ∈ K := by
      have h := keep _ (shift x hx tx (by omega)) _ (shift y hy (by omega) ty) (by omega) (.inr (by omega))
      rw [chord_le xy,put_inside H tx xy ty hi]
      rwa [chord_le (show x+m ≤ y+m by omega),show y+m-(x+m) = y-x by omega] at h
    apply reverse_mem (K.comap (MulAut.conj (Disk.Intervals.put (strand n) c i m)).toMonoidHom)
    rintro x y (rfl|rfl) (rfl|rfl) <;> apply inside _ _ (by assumption) (by assumption) <;> omega
  rw [band_shift H hi start a (by omega) (bound p hp) (bound q hq) (.inr t.1) (by omega)]
  apply reverse_mem
  have su := shift u hu start (by omega)
  have sv := shift v hv (by omega) (by omega)
  have sp := same p hp (.inr t.1)
  have sq := same q hq t.2
  rintro x y (rfl|rfl) (rfl|rfl) <;> apply keep _ (by assumption) _ (by assumption) <;> omega

end Chord
end CatLib.Frobenius.External
