/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:12:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketInsert
public import CatLib.FusionCategory.Frobenius.PacketPull

/-! # The twist of a pair of packets skips an inserted third packet -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord

/-- Remove the contributions of all packets between the two chosen ones. -/
def band (n u v p q : ℕ) : GroupOn n :=
  Intervals.residual (strand n) u (v-u) (p-v) (q-p)

theorem band_eq {u v p q : ℕ} (a : u ≤ v) (b : v ≤ p) (c : p ≤ q) :
    band n u v p q = (twist (strand n) u (p-u))⁻¹ * twist (strand n) u (q-u) *
      (twist (strand n) v (q-v))⁻¹ * twist (strand n) v (p-v) := by
  unfold band Intervals.residual
  rw [show u+(v-u) = v by omega,show v-u+(p-v) = p-u by omega,
    show p-u+(q-p) = q-u by omega,show p-v+(q-p) = q-v by omega]

theorem band_mem (K : Subgroup (GroupOn n)) {u v p q : ℕ}
    (a : u ≤ v) (b : v ≤ p) (c : p ≤ q)
    (h : ∀ x y, (x = u ∨ x = v) → (y = p ∨ y = q) → twist (strand n) x (y-x) ∈ K) :
    band n u v p q ∈ K := by
  rw [band_eq a b c]
  exact K.mul_mem (K.mul_mem (K.mul_mem (K.inv_mem (h u p (.inl rfl) (.inl rfl)))
    (h u q (.inl rfl) (.inr rfl))) (K.inv_mem (h v q (.inr rfl) (.inr rfl))))
    (h v p (.inr rfl) (.inl rfl))

variable {i j m : ℕ}

theorem Insertion.skip (D : Insertion n r S i j m)
    (le : i ≤ j) (hi : j+m ≤ n) (K : Subgroup (GroupOn n))
    (keep : ∀ x ∈ D.marks, ∀ y ∈ D.marks, x ≤ y → y ≤ j →
      MulAut.conj (Disk.Intervals.put (strand n) i j m) (twist (strand n) x (y-x)) ∈ K)
    {u v p q : ℕ} (hu : u ∈ S) (hv : v ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (a : u ≤ v) (b : v ≤ p) (c : p ≤ q) (d : q ≤ j+m)
    (left : v ≤ i ∨ i+m ≤ u) (right : q ≤ i ∨ i+m ≤ p) :
    band n u v p q ∈ K := by
  have before (x : ℕ) (h : x ∈ S) (hx : x ≤ i) : x ∈ D.marks :=
    (D.mem x).mpr (.inl ⟨.inl hx,h⟩)
  have after (x : ℕ) (h : x ∈ S) (hx : i+m ≤ x) (h' : x ≤ j+m) : x-m ∈ D.marks :=
    (D.mem _).mpr (.inr ⟨by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩)
  have H := strand_artin n
  have side (x y) (hx : x ∈ S) (hy : y ∈ S) (xy : x ≤ y) (yn : y ≤ j+m)
      (t : y ≤ i ∨ i+m ≤ x) : twist (strand n) x (y-x) ∈ K := by
    rcases t with l|l
    · have z := keep x (before x hx (by omega)) y (before y hy l) xy (by omega)
      rwa [put_fixed H le hi (by omega) (.inl (by omega)) (.inl l)] at z
    have z := keep _ (after x hx l (by omega)) _ (after y hy (by omega) yn) (by omega) (by omega)
    rwa [put_inside H (by omega) (by omega) (by omega) hi,
      Nat.sub_add_cancel (by omega),show y-m-(x-m) = y-x by omega] at z
  by_cases same : q ≤ i ∨ i+m ≤ u
  · apply band_mem K a b c
    rintro x y (rfl|rfl) (rfl|rfl) <;> apply side _ _ (by assumption) (by assumption) <;> omega
  let L := K.comap (MulAut.conj (Disk.Intervals.put (strand n) i j m)).toMonoidHom
  have hh : band n u v (p-m) (q-m) ∈ L := by
    apply band_mem L a (by omega) (by omega)
    rintro x y (rfl|rfl) (rfl|rfl) <;>
      exact keep _ (before _ (by assumption) (by omega)) _
        (after _ (by assumption) (by omega) (by omega)) (by omega) (by omega)
  change MulAut.conj _ (Intervals.residual _ _ _ _ _) ∈ K at hh
  rwa [put_across H a (by omega) (by omega) (by omega) (by omega) hi,
    Nat.sub_add_cancel (by omega),show q-m-(p-m) = q-p by omega] at hh

end Chord
end CatLib.Frobenius.External
