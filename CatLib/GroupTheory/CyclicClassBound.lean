/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:45 +08:00
-/
module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-! # Bounding the order of a cyclic normal subgroup by the class number

Let conjugation on a cyclic normal subgroup have image of order m and
let s be the number of conjugacy classes meeting the subgroup. Every
such class has at most m elements. Since the image is abelian, its m−1
nontrivial elements account for at least m−1 further classes.
-/

@[expose] public section
namespace CatLib

private theorem cyclic_aut_commute {H : Type*} [Group H] [IsCyclic H]
    (φ ψ : MulAut H) : φ * ψ = ψ * φ := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (hx (φ x))
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hx (ψ x))
  apply MulEquiv.ext
  intro y
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hx y)
  change φ (ψ (x ^ k)) = ψ (φ (x ^ k))
  rw [map_zpow,map_zpow,map_zpow,map_zpow,← hn,← hm,map_zpow,map_zpow,← hn,← hm,
    ← zpow_mul x m n,← zpow_mul x n m,mul_comm m n]

variable {G : Type*} [Group G] [Finite G]

/-- A bound that only uses the class number of the ambient finite group. -/
theorem card_cyclic_normal_le (P : Subgroup G) [P.Normal] [IsCyclic P] :
    4 * Nat.card P ≤ (Nat.card (ConjClasses G) + 1) ^ 2 := by
  classical
  let ρ : G →* MulAut P := MulAut.conjNormal
  let R := ρ.range
  let f : P → ConjClasses G := fun x => ConjClasses.mk x.val
  let S := Set.range f
  obtain ⟨s,hs⟩ := Function.Surjective.hasRightInverse
    (Set.rangeFactorization_surjective (f := f))
  have repr (x : S) : f (s x) = x.val := congrArg Subtype.val (hs x)
  obtain ⟨t,ht⟩ := ρ.rangeRestrict_surjective.hasRightInverse
  have image (r : R) : ρ (t r) = r.val := congrArg Subtype.val (ht r)
  have surj : Function.Surjective (fun a : S × R => a.2.val (s a.1)) := by
    intro x
    let y : S := ⟨f x,x,rfl⟩
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (repr y))
    exact ⟨(y,ρ.rangeRestrict g),Subtype.ext hg⟩
  have bound := Nat.card_le_card_of_surjective _ surj
  rw [Nat.card_prod] at bound
  have constant {a b : G} (h : ConjClasses.mk a = ConjClasses.mk b) : ρ a = ρ b := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    rw [map_mul,map_mul,map_inv,cyclic_aut_commute (ρ g),mul_inv_cancel_right]
  have kills (x : P) : ρ x.val = 1 := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    rw [show ρ = MulAut.conjNormal from rfl,MulAut.conjNormal_apply]
    have comm : x.val * y.val = y.val * x.val :=
      congrArg Subtype.val (isMulCommutative_iff.mp inferInstance x y)
    rw [comm,mul_inv_cancel_right]
    rfl
  let j : S ⊕ {r : R // r ≠ 1} → ConjClasses G :=
    Sum.elim Subtype.val (fun r => ConjClasses.mk (t r.val))
  have disj (x : S) (r : {r : R // r ≠ 1}) : j (.inl x) ≠ j (.inr r) := by
    intro h
    have h' := constant ((repr x).trans h)
    rw [image,kills] at h'
    exact r.property (Subtype.ext h'.symm)
  have inj : Function.Injective j := by
    rintro (x|r) (y|q) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (disj x q h).elim
    · exact (disj y r h.symm).elim
    · have h' : ρ (t r.val) = ρ (t q.val) := constant h
      rw [image,image] at h'
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext h'))
  have add := Nat.card_le_card_of_injective j inj
  rw [Nat.card_sum] at add
  have cut : Nat.card {r : R // r ≠ 1} = Nat.card R - 1 := by
    let := Fintype.ofFinite R
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun r => r = 1)]
    simp
  rw [cut] at add
  calc
    _ ≤ 4 * (Nat.card S * Nat.card R) := Nat.mul_le_mul_left 4 bound
    _ ≤ (Nat.card S + Nat.card R) ^ 2 := by rw [← mul_assoc]; exact four_mul_le_sq_add _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

/-- A prime divisor larger than the complementary factor gives a
normal cyclic Sylow subgroup. -/
theorem prime_le_of_card_lt_sq {p : ℕ} (hp : p.Prime)
    (dvd : p ∣ Nat.card G) (small : Nat.card G < p ^ 2) :
    4 * p ≤ (Nat.card (ConjClasses G) + 1) ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have lower := Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card dvd)
  have upper := Nat.le_of_dvd Nat.card_pos P.1.card_subgroup_dvd_card
  have card : Nat.card P = p := by
    obtain ⟨m,hm⟩ := P.2.exists_card_eq
    have lt : m < 2 := by
      by_contra! ge
      exact (upper.trans_lt small).not_ge (hm.symm ▸ Nat.pow_le_pow_right hp.pos ge)
    rcases m with _|m
    · rw [hm,pow_zero] at lower
      exact (hp.one_lt.not_ge lower).elim
    · rw [hm,show m + 1 = 1 by omega,pow_one]
  have index : P.index < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    conv_lhs => lhs; rw [← card]
    rw [Subgroup.card_mul_index,← pow_two]
    exact small
  have eq := (card_sylow_modEq_one p G).eq_of_lt_of_lt
    ((Nat.le_of_dvd (show 0 < P.index from Nat.card_pos (α := G ⧸ (P : Subgroup G))) P.card_dvd_index).trans_lt index) hp.one_lt
  let : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp eq).1
  let : IsCyclic P := isCyclic_of_prime_card card
  rw [← card]
  exact card_cyclic_normal_le P.1

end CatLib
