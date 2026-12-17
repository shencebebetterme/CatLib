/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:23:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkKernel

/-! # Removing three consecutive marks gains four dimensions -/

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
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem small_pair {i m j : S} (adj : (CyclicGap i m ∧ CyclicGap m j) ∨ (CyclicGap j m ∧ CyclicGap m i))
    (hit : F i j (v i) ≠ 0)
    (small : finrank ℂ (K ({i,m} : Set S)ᶜ) ≤ 2) :
    ∃ t : ℂ, F i j (v i) = t • (v i - v m) := by
  let A := Submodule.span ℂ {v i, v m}
  have im : i ≠ m := adj.elim (fun h => h.1.ne) (fun h => h.2.ne.symm)
  have mj : m ≠ j := adj.elim (fun h => h.2.ne) (fun h => h.1.ne.symm)
  have le : A ≤ K ({i,m} : Set S)ᶜ := by
    unfold A
    rw [Submodule.span_le]
    rintro _ (rfl|h) k l hk hl
    · exact w.support k l i (by grind) (by grind)
    rw [Set.mem_singleton_iff] at h
    subst_vars
    exact w.support k l m (by grind) (by grind)
  have gt : Submodule.span ℂ {v m} < A := by
    refine lt_iff_le_not_ge.mpr ⟨Submodule.span_mono (by simp),fun h => ?_⟩
    obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp
      (h (show v i ∈ A from Submodule.subset_span (by simp)))
    apply hit
    rw [← e,map_smul,w.support _ _ _ im.symm mj,smul_zero]
  have dim := Submodule.finrank_lt_finrank_of_lt gt
  rw [finrank_span_singleton (show v m ≠ 0 by simp)] at dim
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  obtain ⟨t,s,h⟩ := Submodule.mem_span_pair.mp (show F i j (v i) ∈ A by rw [eq]; exact w.short_mem adj)
  have last := congrArg Prod.snd h
  change t • (1 : ℂ) + s • (1 : ℂ) = 1 - 1 at last
  simp only [smul_eq_mul,mul_one,sub_self] at last
  refine ⟨t,?_⟩
  rw [← h,eq_neg_of_add_eq_zero_right last,neg_smul,smul_sub,sub_eq_add_neg]

theorem big_pair (size : 6 ≤ S.card) {p q : S} (g : Gap p q) {a l i m b : S} (al : CyclicGap a l) (li : CyclicGap l i) (im : CyclicGap i m) (mb : CyclicGap m b)
    (lp : l ≠ p) (lq : l ≠ q) (mp : m ≠ p) (mq : m ≠ q) :
    3 ≤ finrank ℂ (K ({i,l} : Set S)ᶜ) ∨ 3 ≤ finrank ℂ (K ({i,m} : Set S)ᶜ) := by
  by_contra! small
  have lm := CyclicGap.two w.size li im
  have u : F i a (v i) ≠ 0 := by rw [w.rules.symm]; exact (w.hit_next size al li).2
  have z := (w.hit_next size im mb).1
  apply w.incompatible li.ne (CyclicGap.three w.size li im mb) im.ne.symm
    (CyclicGap.three w.size al li im).symm u z
    (w.small_pair (.inr ⟨al,li⟩) u (by omega))
    (w.small_pair (.inl ⟨im,mb⟩) z (by omega))
  intro eq
  obtain ⟨j,hj,hit⟩ := w.reaches l g lp.symm lq.symm
  exact hit ((congrArg (F l j) eq).trans (w.support _ _ _ (by grind) (by grind)))

theorem triple_step (size : 6 ≤ S.card) {P Q : Set S} (sub : Q ⊆ P)
    {p q a l i m b : S} (g : Gap p q) (hp : p ∈ Q) (hq : q ∈ Q)
    (al : CyclicGap a l) (li : CyclicGap l i) (im : CyclicGap i m) (mb : CyclicGap m b)
    (hl : l ∈ P) (hi : i ∈ P) (hm : m ∈ P)
    (zl : l ∉ Q) (zi : i ∉ Q) (zm : m ∉ Q) :
    finrank ℂ (K P) + 4 ≤ finrank ℂ (K Q) := by
  have step (j k : S) (hj : j ∈ P) (hk : k ∈ P) (zj : j ∉ Q) (zk : k ∉ Q)
      (ne : k ≠ i) (ne' : k ≠ j) (big : 3 ≤ finrank ℂ (K ({i,j} : Set S)ᶜ)) :
      finrank ℂ (K P) + 4 ≤ finrank ℂ (K Q) := by
    let R := insert k Q
    have h := w.kernel_sum (P := P) (Q := ({i,j} : Set S)ᶜ) (R := R)
      (by grind) (by unfold R; grind) g (by simp [R,hp]) (by simp [R,hq])
    have t := w.kernel_step (P := R) (Q := Q) (Set.subset_insert _ _) g hp hq
      (Set.mem_insert k Q) zk
    omega
  rcases w.big_pair size g al li im mb (by grind) (by grind) (by grind) (by grind) with h|h
  · exact step l m hl hm zl zm im.ne.symm (CyclicGap.two w.size li im).symm h
  exact step m l hm hl zm zl li.ne (CyclicGap.two w.size li im) h

end WindowWitness
end CatLib.Frobenius.External.Chord
