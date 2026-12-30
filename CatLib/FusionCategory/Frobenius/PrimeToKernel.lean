/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:54:13 +08:00
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic

/-! # What a prime-to-q specialization preserves

An epimorphism of profinite groups preserving all finite prime-to-q
quotients has kernel contained in every closed normal subgroup containing
the pro-q elements. The compactness argument for pro-q parts adapts
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/PadicSection/EigenvalueCount/ProPrimeElements.lean
(Apache 2.0, see LICENSES/gln). Here it suffices to retain a nonidentity
element in a prescribed quotient, so only the prime-to-q part of n! is
needed in the exponent.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Filter Topology Set

variable {P B : Type} [Group P] [TopologicalSpace P] [Group B] {q : ℕ}

def Primary (q : ℕ) (x : P) : Prop :=
  Tendsto (fun n : ℕ => x^(q^n)) atTop (𝓝 1)

/-- Every finite quotient of order prime to q factors through s. -/
def RetainsPrimeTo (q : ℕ) (s : P →* B) : Prop :=
  ∀ N : OpenNormalSubgroup P, ¬q ∣ Nat.card (P ⧸ N.toSubgroup) → s.ker ≤ N.toSubgroup

variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]

theorem primary_iff (x : P) : Primary q x ↔
    ∀ H : OpenNormalSubgroup P, ∃ k : ℕ, x^(q^k) ∈ H := by
  refine ⟨fun h H => (h.eventually_mem (H.isOpen.mem_nhds (H.one_mem))).exists,?_⟩
  intro h U hU
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp hU
  obtain ⟨H,inc⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  obtain ⟨k,hk⟩ := h H
  refine mem_atTop_sets.mpr ⟨k,fun n hn => sub (inc ?_)⟩
  change x^(q^n) ∈ H.toSubgroup
  obtain ⟨m,hm⟩ := pow_dvd_pow q hn
  rw [hm,pow_mul]
  exact H.toSubgroup.pow_mem hk _

theorem primary_outside (hq : q.Prime) (H : OpenNormalSubgroup P)
    (div : q ∣ Nat.card (P ⧸ H.toSubgroup)) : ∃ x : P, Primary q x ∧ x ∉ H := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' q div
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  choose a m hm ha using fun n => Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero n)
    q hq.ne_one
  obtain ⟨x,hx⟩ : ∃ x, MapClusterPt x atTop (fun n : ℕ => g ^ m n) :=
    exists_clusterPt_of_compactSpace _
  have near (N : OpenNormalSubgroup P) :
      ∃ᶠ n in atTop, ((g^m n : P) : P ⧸ N.toSubgroup) = (x : P ⧸ N.toSubgroup) :=
    hx.frequently (((IsLocallyConstant.iff_continuous _).mpr
      (QuotientGroup.continuous_mk (N := N.toSubgroup))).eventually_eq x)
  refine ⟨x,?_,?_⟩
  · apply (primary_iff x).mpr
    intro N
    obtain ⟨n,hn,e⟩ := frequently_atTop.mp (near N) (Nat.card (P ⧸ N.toSubgroup))
    refine ⟨a n,(QuotientGroup.eq_one_iff _).mp ?_⟩
    rw [QuotientGroup.mk_pow,← e,QuotientGroup.mk_pow,← pow_mul,mul_comm,← ha n]
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (Nat.card_pos (α := P ⧸ N.toSubgroup)) hn
    rw [hb,pow_mul,pow_card_eq_one',one_pow]
  intro mem
  obtain ⟨n,hn⟩ := (near H).exists
  rw [QuotientGroup.mk_pow,(QuotientGroup.eq_one_iff _).mpr mem] at hn
  exact hm n (hy ▸ orderOf_dvd_of_pow_eq_one hn)

theorem RetainsPrimeTo.ker_le {s : P →* B} (h : RetainsPrimeTo q s) (hq : q.Prime)
    (N : Subgroup P) [N.Normal] (closed : IsClosed (N : Set P))
    (kill : ∀ x : P, Primary q x → x ∈ N) : s.ker ≤ N := by
  intro x hx
  by_contra ne
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (closed.isOpen_compl.preimage (continuous_const (y := x) |>.mul continuous_inv))
    (show x * (1 : P)⁻¹ ∉ N by simpa using ne)
  let K : OpenNormalSubgroup P := ⟨⟨N ⊔ H.toSubgroup,
    Subgroup.isOpen_mono le_sup_right H.isOpen⟩,inferInstance⟩
  have inc : N ≤ K.toSubgroup := le_sup_left
  have no : ¬q ∣ Nat.card (P ⧸ K.toSubgroup) := by
    intro div
    obtain ⟨y,hy,hn⟩ := primary_outside hq K div
    exact hn (inc (kill y hy))
  obtain ⟨a,ha,b,hb,hab⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ N ⊔ H.toSubgroup from h K no hx)
  exact (show x * b⁻¹ ∉ N from hH hb) (by rw [← hab,mul_inv_cancel_right]; exact ha)

end CatLib.Frobenius.External.Companion
