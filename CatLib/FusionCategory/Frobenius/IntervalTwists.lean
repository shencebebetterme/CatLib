/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:27:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalSlide

/-! # Full twists and windings on intervals of a longer word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] (s : ℕ → G) {N : ℕ}

variable {s} {i n : ℕ}

/-- A map placing the successive generators starting at i. -/
def Places (s : ℕ → G) (i : ℕ) (φ : GroupOn n →* G) : Prop :=
  ∀ k, φ (generator n k) = s (i+k.val)

theorem Places.add {φ : GroupOn (n+1) →* G} (h : Places s i φ) :
    Places s (i+1) (φ.comp (addStrand n)) := by
  intro k
  rw [MonoidHom.comp_apply,addStrand_generator,h]
  congr 1
  simp only [BraidPadding.shift]
  omega

theorem Places.wind_map {φ : GroupOn (n+1) →* G} (h : Places s i φ) :
    φ (around n) = wind s i n := by
  induction n generalizing i with
  | zero => rw [around,map_one,wind]
  | succ n ih =>
    have he := ih h.add
    rw [MonoidHom.comp_apply] at he
    rw [around,map_mul,map_mul,h,he,wind]; rfl

theorem Places.twist_map {φ : GroupOn n →* G} (h : Places s i φ) :
    φ (fullTwist n) = twist s i n := by
  induction n generalizing i with
  | zero => rw [fullTwist,map_one,twist]
  | succ n ih =>
    have he := ih h.add
    rw [MonoidHom.comp_apply] at he
    rw [fullTwist,map_mul,he,h.wind_map,twist]

variable (H : Artin s N)

def place (i n : ℕ) (hn : i+n ≤ N) : GroupOn n →* G :=
  ArtinBraid.lift (fun k => s (i+k.val))
    (fun j k h => (H.far _ _ (by omega) (by omega)).eq)
    (fun j k h => by
      rw [show i+k.val = i+j.val+1 by omega]
      exact H.near _ (by omega))

theorem placed (i n : ℕ) (hn : i+n ≤ N) : Places s i (place H i n hn) :=
  fun _ => lift_generator ..

include H in
theorem restrict_twist (i n : ℕ) (hn : i+n ≤ N) (g : G)
    (h : ∀ k, i ≤ k → k+1 < i+n → Commute g (s k)) :
    Commute g (twist s i n) := by
  rw [← (placed H i n hn).twist_map]
  apply commute_all
  intro k
  rw [placed H i n hn k]
  exact h _ (by omega) (by omega)

include H in
theorem twist_local (i n k : ℕ) (hn : i+n ≤ N) (lo : i ≤ k) (hi : k+1 < i+n) :
    Commute (twist s i n) (s k) := by
  obtain ⟨p,rfl⟩ : ∃ p, k = i+p := ⟨k-i,by omega⟩
  have h := (full_central (generator n ⟨p,by omega⟩)).map (place H i n hn)
  rw [(placed H _ _ hn).twist_map, placed H i n hn] at h
  exact h

include H in
theorem wind_local (i n k : ℕ) (hn : i+n < N) (lo : i < k) (hi : k ≤ i+n-1) :
    Commute (wind s i n) (s k) := by
  obtain ⟨p,rfl⟩ : ∃ p, k = i+1+p := ⟨k-i-1,by omega⟩
  have hh : i+(n+1) ≤ N := by omega
  have h := (around_commutes (generator n ⟨p,by omega⟩)).map (place H i (n+1) hh)
  rw [(placed H _ _ hh).wind_map,addStrand_generator,placed H i (n+1) hh] at h
  simpa only [BraidPadding.shift,show i+(p+1) = i+1+p by omega] using h

include H in
theorem nested (i n j m : ℕ) (hn : i+n ≤ N) (lo : i ≤ j) (hi : j+m ≤ i+n) :
    Commute (twist s i n) (twist s j m) :=
  restrict_twist H j m (by omega) _ fun k h h' => twist_local H i n k hn (by omega) (by omega)

include H in
theorem disjoint (i n j m : ℕ) (hn : j+m ≤ N) (h : i+n ≤ j) :
    Commute (twist s i n) (twist s j m) := by
  refine restrict_twist H j m hn _ ?_
  intro k hk hk'
  symm
  refine restrict_twist H i n (by omega) _ ?_
  intro p hp hp'
  exact (H.far p k (by omega) (by omega)).symm

include H in
theorem wind_twist (i n m : ℕ) (hn : i+n < N) (hm : m ≤ n) :
    Commute (wind s i n) (twist s (i+1) m) :=
  restrict_twist H _ _ (by omega) _ fun k h h' => wind_local H i n k hn (by omega) (by omega)

end CatLib.Frobenius.Disk.Intervals
