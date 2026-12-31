/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:20:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelFraming

/-! # Sphere relations on a doubled strand up to turns of the pair -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Double
variable {n m r i j k : ℕ}

variable {G : Type} [Group G] {s : ℕ → G}

theorem action_twist (h : Artin s (n+1)) (e : i+m ≤ n) :
    action h (twist (strand n) i m) = twist (step s n) i m := by
  have t : Places (step s n) i ((action h).comp (place (strand_artin n) i m e)) := by
    intro l
    rw [MonoidHom.comp_apply,placed,strand,dite_eq_left (by omega),action_generator]
  rw [← (placed (strand_artin n) i m e).twist_map]
  exact t.twist_map

abbrev line (r n : ℕ) : ℕ → Full r n := project r n ∘ strand n

theorem line_artin (r n : ℕ) : Artin (line r n) n := map_artin _ (strand_artin _)

abbrev cable (r n : ℕ) := action (line_artin r (n+1))

def expanded (r : ℕ) (z : Fin n) (i j : ℕ) :=
  project r (n+1) (arc (strand (n+1)) (gap z i) (gap z j))

theorem read_expanded (r : ℕ) (z : Fin n) (ij : i < j) (jn : j ≤ n) :
    Commute (line r (n+1) z) (expanded r z i j) ∧
    ∃ k : ℤ, Reads z (cable r n (arc (strand n) i j))
      (expanded r z i j * line r (n+1) z ^ k) := by
  have u := read_arc (line_artin r (n+1)) z ij jn
  change Commute _ (arc _ _ _) ∧ _ at u
  have e : expanded r z i j = arc (line r (n+1)) (gap z i) (gap z j) :=
    map_twist _ _ _ _
  rw [arc,cable,action_twist _ (by omega),e]
  obtain ⟨h,c,t,p⟩ := u
  refine ⟨h,?_⟩
  rcases t with rfl|rfl
  · exact ⟨0,by rw [zpow_zero]; exact p⟩
  exact ⟨-2,by rw [zpow_neg,zpow_ofNat]; exact p⟩

theorem power_turn (r d : ℕ) (ij : i < j) (jn : j ≤ n)
    (v : ∀ z : Fin n, ∃ k : ℤ, expanded r z i j ^ d = line r (n+1) z ^ k) :
    arc (strand n) i j ^ d ∈ turns (line_artin r (n+1)) := by
  intro z
  obtain ⟨u,l,h⟩ := read_expanded r z ij jn
  obtain ⟨k,e⟩ := v z
  have w := h.pow d
  rw [(u.symm.zpow_right l).mul_pow,e] at w
  exact ⟨k+l*(d : ℤ),by rw [map_pow,zpow_add,zpow_mul,zpow_natCast]; exact w⟩

theorem disk_turn (r : ℕ) {g : GroupOn n} (h : DiskTwist g) :
    g ^ r ∈ turns (line_artin r (n+1)) := by
  obtain ⟨m,a,hm,rfl⟩ := External.disk_collision h
  rw [conj_pow]
  apply Subgroup.Normal.conj_mem (inferInstance : (turns (line_artin r (n+1))).Normal)
  rcases Nat.eq_zero_or_pos m with e|e
  · rw [e,twist,one_pow]; exact Subgroup.one_mem _
  rw [show twist (strand n) (n-m) m = arc (strand n) (n-m) n by
    rw [arc,show n-(n-m)=m by omega]]
  apply power_turn r r (by omega) le_rfl
  intro z
  refine ⟨0,?_⟩
  rw [zpow_zero]
  exact full_period r (interval_twist _ _ _ (by unfold gap; split_ifs <;> omega))

theorem all_turn (r n : ℕ) : fullTwist n ∈ turns (line_artin r (n+1)) := by
  by_cases e : n = 0
  · subst n; rw [fullTwist]; exact Subgroup.one_mem _
  have t : arc (strand n) 0 n ^ 1 = fullTwist n := by
    rw [pow_one,arc,Nat.sub_zero,full_interval]
  rw [← t]
  apply power_turn r 1 (by omega) le_rfl
  intro z
  refine ⟨0,?_⟩
  rw [pow_one,zpow_zero,expanded,gap,gap,ite_eq_right (by omega),ite_eq_left z.isLt,arc,
    Nat.sub_zero,full_interval,full_outer r (.full _)]

/-- When the omitted strand is the one doubled, the complement becomes
the twist around the pair itself. -/
theorem outside_turn (r n : ℕ) :
    addStrand n (fullTwist n) ∈ turns (line_artin r (n+2)) := by
  rw [← full_interval,External.addStrand_interval _ _ (by omega)]
  rcases Nat.eq_zero_or_pos n with e|e
  · subst n; rw [twist]; exact Subgroup.one_mem _
  have t : arc (strand (n+1)) 1 (n+1) ^ 1 = twist (strand (n+1)) (0+1) n := by
    rw [pow_one,arc]
    exact congrArg (twist (strand (n+1)) 1) (Nat.add_sub_cancel n 1)
  rw [← t]
  apply power_turn r 1 (by omega) le_rfl
  intro z
  rw [pow_one,expanded,gap,gap,ite_eq_left z.isLt,arc]
  by_cases h : z.val < 1
  · refine ⟨2,?_⟩
    rw [ite_eq_left h,show n+1+1-(1+1) = n by omega,
      ← full_complement r (by omega : 1+1+n = n+2),twist_two,map_pow,zpow_ofNat,
      show z.val = 0 by omega]
    rfl
  refine ⟨0,?_⟩
  rw [ite_eq_right h,zpow_zero]
  simp only [Nat.add_sub_cancel]
  apply full_outer
  have k := OuterTwist.complement (n+1)
  rw [← full_interval,External.addStrand_interval _ _ (by omega)] at k
  exact k

theorem outer_turn (r : ℕ) {g : GroupOn n} (h : OuterTwist g) :
    g ∈ turns (line_artin r (n+1)) := by
  induction h with
  | full n => exact all_turn r n
  | complement n => exact outside_turn r n
  | conjugate _ _ ih => exact Subgroup.Normal.conj_mem inferInstance _ ih _

theorem relations_turn (r n : ℕ) :
    relations r (Association.Pure n) ≤
      (turns (line_artin r (n+1))).comap (Association.Pure n).subtype := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨b,hb,rfl⟩
  change b.val ^ exponent r _ b ∈ turns _
  unfold exponent
  split
  · rename_i h
    rw [pow_one]; exact outer_turn _ h
  exact disk_turn _ hb

end Double

end CatLib.Frobenius.Growth
