/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:08:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjacentPentagon
public import CatLib.FusionCategory.Frobenius.ProfiniteImages

/-! # One pentagon word works on every ordered set of five cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Double
open Disk.Intervals Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] {s : ℕ → G} {N i j k l : ℕ}

theorem shorten {a b c d e : ℕ} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (en : e ≤ N+1) (l : a+4 < e) :
    ∃ (z : Fin N) (r t u v y : ℕ), r < t ∧ t < u ∧ u < v ∧ v < y ∧ y ≤ N ∧
      gap z r = a ∧ gap z t = b ∧ gap z u = c ∧ gap z v = d ∧ gap z y = e := by
  by_cases x : a+1 < b
  · refine ⟨⟨a,by omega⟩,a,b-1,c-1,d-1,e-1,?_⟩
    simp only [gap]; split_ifs <;> omega
  by_cases y : b+1 < c
  · refine ⟨⟨b,by omega⟩,a,b,c-1,d-1,e-1,?_⟩
    simp only [gap]; split_ifs <;> omega
  by_cases t : c+1 < d
  · refine ⟨⟨c,by omega⟩,a,b,c,d-1,e-1,?_⟩
    simp only [gap]; split_ifs <;> omega
  refine ⟨⟨d,by omega⟩,a,b,c,d,e-1,?_⟩
  simp only [gap]; split_ifs <;> omega

section
variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {f : FreePair}

attribute [local instance] permTop permDisc

theorem finite_five (w : PentagonWord f) (h : Artin s N) {a b c d e : ℕ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (en : e ≤ N) :
    Five s f a b c d e := by
  induction N generalizing G a b c d e with
  | zero => omega
  | succ n ih =>
    by_cases l : a+4 < e
    · obtain ⟨z,r,t,u,v,y,rt,tu,uv,vy,yn,rfl,rfl,rfl,rfl,rfl⟩ := shorten ab bc cd de en l
      have q := ih (artin h) rt tu uv vy yn
      have left := (read_word w h z (i := u) (j := y) (k := r) (l := v)
        (by omega) yn (by omega) (by omega)).mul
        (read_word w h z (i := t) (j := y) (k := r) (l := u)
          (by omega) yn (by omega) (by omega))
      have right := ((read_word w h z (i := t) (j := v) (k := r) (l := u)
        (by omega) (by omega) (by omega) (by omega)).mul
        (read_word w h z (i := t) (j := y) (k := r) (l := v)
          (by omega) yn (by omega) (by omega))).mul
        (read_word w h z (i := u) (j := y) (k := t) (l := v)
          (by omega) yn (by omega) (by omega))
      unfold Five at q
      rw [q] at left
      exact left.unique right
    rw [show b = a+1 by omega,show c = a+2 by omega,show d = a+3 by omega,
      show e = a+4 by omega]
    exact adjacent w h (by omega)

end

variable {H : Type} [Group H]

theorem map_wind (p : G →* H) (s : ℕ → G) (i l : ℕ) :
    p (wind s i l) = wind (p ∘ s) i l := by
  induction l generalizing i with
  | zero => rw [wind,wind,map_one]
  | succ l ih => rw [wind,wind,map_mul,map_mul,ih]; rfl

theorem map_twist (p : G →* H) (s : ℕ → G) (i l : ℕ) :
    p (twist s i l) = twist (p ∘ s) i l := by
  induction l generalizing i with
  | zero => rw [twist,twist,map_one]
  | succ l ih => rw [twist,twist,map_mul,map_wind,ih]

theorem map_artin (p : G →* H) (h : Artin s N) : Artin (p ∘ s) N where
  far i j e r := (h.far i j e r).map p
  near i e := by simpa only [map_mul,Function.comp_apply] using congrArg p (h.near i e)


variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] {f : FreePair}

open External.Companion.Specialization.Images

theorem five (w : PentagonWord f) (h : Artin s N) {a b c d e : ℕ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (en : e ≤ N) :
    Five s f a b c d e := by
  apply separate
  intro U
  let p : G →ₜ* G ⧸ U.toSubgroup := ⟨project U,continuous_quotient_mk'⟩
  change p _ = p _
  simp only [map_mul,evaluate_map,arc,show ∀ i k, p (twist s i k) =
    twist (project U ∘ s) i k from map_twist (project U) s]
  exact finite_five w (map_artin (project U) h) ab bc cd de en

end CatLib.Frobenius.Growth.Double
