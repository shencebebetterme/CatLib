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

theorem small_pair {i m j : S} (adj : (Gap i m ∧ Gap m j) ∨ (Gap j m ∧ Gap m i))
    (hit : F i j (v i) ≠ 0)
    (small : finrank ℂ (K ({i,m} : Set S)ᶜ) ≤ 2) :
    ∃ t : ℂ, F i j (v i) = t • (v i - v m) := by
  let A := Submodule.span ℂ {v i, v m}
  have im : i ≠ m := adj.elim (fun h => h.1.lt.ne) (fun h => h.2.lt.ne.symm)
  have mj : m ≠ j := adj.elim (fun h => h.2.lt.ne) (fun h => h.1.lt.ne.symm)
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

theorem big_pair {p q : S} (g : Gap p q) {a l i m b : S} (al : Gap a l) (li : Gap l i) (im : Gap i m) (mb : Gap m b)
    (lp : l ≠ p) (lq : l ≠ q) (mp : m ≠ p) (mq : m ≠ q) :
    3 ≤ finrank ℂ (K ({i,l} : Set S)ᶜ) ∨ 3 ≤ finrank ℂ (K ({i,m} : Set S)ᶜ) := by
  by_contra! small
  have h₁ := al.lt
  have h₂ := li.lt
  have h₃ := im.lt
  have h₄ := mb.lt
  have u : F i a (v i) ≠ 0 := by rw [w.rules.symm]; exact (w.short al li).2
  have z := (w.short im mb).1
  apply w.incompatible h₂.ne (by grind) h₃.ne.symm (by grind) u z
    (w.small_pair (.inr ⟨al,li⟩) u (by omega))
    (w.small_pair (.inl ⟨im,mb⟩) z (by omega))
  intro eq
  obtain ⟨j,hj,hit⟩ := w.reaches l g lp.symm lq.symm
  exact hit ((congrArg (F l j) eq).trans (w.support _ _ _ (by grind) (by grind)))

theorem triple_step {P Q : Set S} (sub : Q ⊆ P)
    {p q a l i m b : S} (g : Gap p q) (hp : p ∈ Q) (hq : q ∈ Q)
    (al : Gap a l) (li : Gap l i) (im : Gap i m) (mb : Gap m b)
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
  rcases w.big_pair g al li im mb (by grind) (by grind) (by grind) (by grind) with h|h
  · exact step l m hl hm zl zm im.lt.ne.symm (li.lt.trans im.lt).ne.symm h
  exact step m l hm hl zm zl li.lt.ne (li.lt.trans im.lt).ne h

end WindowWitness
end CatLib.Frobenius.External.Chord
