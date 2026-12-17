/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:37:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NeighborTwists

/-! # Noncommutation at every four consecutive cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage TwistQuotient groupCohomology Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ} {G : Type} [Group G]
    {f : orderedMoving (n := n) r 1 S →* G}
local notation "T" => bothEnds (S := S) n r

def Neighbors (f : orderedMoving (n := n) r 1 S →* G) : Prop :=
  ∀ x y z w : S, Gap x y → Gap y z → Gap z w → ¬ Commute (f (T x z)) (f (T y w))

theorem neighbors_of_nontrivial (ok : S ⊆ Finset.Icc 1 n) (d : DetectsPackets f)
    (nt : ¬ ∀ g, f g = 1) : Neighbors f := by
  intro x y z w a b c h
  have h0 := (d.neighbors ok a b c h).1
  let u := S.orderIsoOfFin rfl
  let t (i : ℕ) := if e : i < S.card then u ⟨i,e⟩ else x
  have val (i : S) : t (u.symm i).val = i := by
    simp only [t,dite_eq_left (u.symm i).isLt,Fin.eta,OrderIso.apply_symm_apply]
  have next (i : ℕ) (e : i+1 < S.card) : Gap (t i) (t (i+1)) := by
    rw [show t i = u ⟨i,by omega⟩ from dite_eq_left _,show t (i+1) = u ⟨i+1,e⟩ from dite_eq_left _]
    refine ⟨u.strictMono (Nat.lt_succ_self i),fun l => ?_⟩
    obtain ⟨k,rfl⟩ := u.surjective l
    rcases le_or_gt k.val i with r|r
    · exact .inl (u.monotone r)
    exact .inr (u.monotone r)
  have adj {i j : S} (e : Gap i j) : (u.symm j).val = (u.symm i).val + 1 := by
    have l := u.symm.strictMono e.lt
    have q := next (u.symm i).val (by omega)
    rw [val] at q
    have m := (e.out _).resolve_left q.lt.not_ge
    have v := u.symm.monotone m
    simp only [t,dite_eq_left (show (u.symm i).val + 1 < S.card by omega),OrderIso.symm_apply_apply] at v
    change (u.symm j).val ≤ (u.symm i).val + 1 at v
    omega
  let A (i : ℕ) := f (T (t i) (t (i+2))) = 1
  have move (i : ℕ) (e : i+3 < S.card) : A i ↔ A (i+1) := by
    have k := d.neighbors ok (next i (by omega)) (next (i+1) (by omega)) (next (i+2) e)
    exact ⟨fun g => (k (g.symm ▸ Commute.one_left _)).2,
      fun g => (k (g.symm ▸ Commute.one_right _)).1⟩
  have chain (i : ℕ) (e : i+2 < S.card) : A 0 ↔ A i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (move i e)
  have t1 := adj a
  have t2 := adj b
  have start : A 0 := by
    rw [chain (u.symm x).val (by omega)]
    unfold A
    rw [val,show (u.symm x).val + 2 = (u.symm z).val by omega,val]
    exact h0
  have all (l : ℕ) : ∀ i j, i < j → j < S.card → j-i = l → f (T (t i) (t j)) = 1 := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro i j ij hj e
      by_cases small : j ≤ i+2
      · rcases (by omega : j = i+1 ∨ j = i+2) with rfl|rfl
        · exact d.side ok (next i hj)
        exact (chain i hj).mp start
      have x1 := next i (by omega)
      have x2 := next (i+1) (by omega)
      have x3 : t (i+2) < t j := by
        unfold t
        rw [dite_eq_left (by omega),dite_eq_left hj]
        exact u.strictMono (show i+2 < j by omega)
      apply d.inside ok x1.lt x2 x3
      · rw [packetStep,map_mul,map_inv,d.side ok x1,
          ih _ (show i+2-i < l by omega) i (i+2) (by omega) (by omega) rfl,inv_one,mul_one]
      rw [packetStep,map_mul,map_inv,both_swap n r (t j) (t (i+1)),both_swap n r (t j) (t (i+2)),
        ih _ (show j-(i+1) < l by omega) (i+1) j (by omega) hj rfl,
        ih _ (show j-(i+2) < l by omega) (i+2) j (by omega) hj rfl,inv_one,mul_one]
  apply nt
  have le : ⊤ ≤ f.ker := by
    apply generated
    intro i j ij
    rw [← both_lt ij,MonoidHom.mem_ker]
    have g := all _ _ _ (Fin.lt_def.mp (u.symm.strictMono ij)) (u.symm j).isLt rfl
    rwa [val,val] at g
  exact fun g => le (Subgroup.mem_top _)

theorem boundary_neighbors (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) : Neighbors B.ρ.toHomUnits := by
  have a : Neighbors (send b) :=
    neighbors_of_nontrivial ok (detects_packets B hr ok size irr b hb bad) (by
      intro e
      apply bad
      refine (H1π_eq_zero_iff b).mpr ⟨0,funext fun g => ?_⟩
      have z := send_apply b g 0
      rw [e,map_one,Equiv.Perm.one_apply,map_zero,zero_sub] at z
      change B.ρ g 0 - 0 = b g
      rw [map_zero,sub_zero]
      exact neg_eq_zero.mp z.symm |>.symm)
  intro x y z w xy yz zw h
  apply a x y z w xy yz zw
  obtain ⟨v,hv⟩ := local_edges B b ok size hb {x.val,y.val,z.val,w.val}
    (lt_of_le_of_lt (Finset.card_insert_le _ _)
      (lt_of_le_of_lt (Nat.succ_le_succ Finset.card_le_three) (by omega)))
  have g : T x z ∈ fixesNegative b v := by
    rw [both_lt (xy.lt.trans yz.lt)]
    exact hv _ _ (xy.lt.trans yz.lt) (by simp) (by simp)
  have k : T y w ∈ fixesNegative b v := by
    rw [both_lt (yz.lt.trans zw.lt)]
    exact hv _ _ (yz.lt.trans zw.lt) (by simp) (by simp)
  rw [Commute,SemiconjBy,← map_mul,← map_mul]
  have e : B.ρ (T x z * T y w) = B.ρ (T y w * T x z) := by
    rw [map_mul,map_mul]
    exact congrArg Units.val h.eq
  have eq : b (T x z * T y w) = b (T y w * T x z) := by
    rw [← show B.ρ _ v - v = _ from (fixesNegative b v).mul_mem g k,
      ← show B.ρ _ v - v = _ from (fixesNegative b v).mul_mem k g,e]
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext e
  apply Equiv.ext
  intro u
  change B.ρ (T x z*T y w) u - b (T x z*T y w) = B.ρ (T y w*T x z) u - b (T y w*T x z)
  rw [e,eq]

end CatLib.Frobenius.External.Chord
