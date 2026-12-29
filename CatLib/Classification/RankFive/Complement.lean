/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:08:41 +08:00
-/
module

public import CatLib.Classification.RankFive.SmallOrbit
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Complementary rows in rank five

With three vacuum conjugates there are at most two complementary rows,
hence both signed weights are rational. With two vacuum conjugates a
nonrational complementary weight instead forces a second transposed pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

namespace MassProfile
variable {ι : Type*} [Fintype ι] (m : MassProfile ι)


private theorem order_two :
    ∀ p : Equiv.Perm (Fin 2), p ^ 2 = 1 := by decide +kernel

private theorem order_three :
    ∀ p : Equiv.Perm (Fin 3), p ^ 2 = 1 ∨ p ^ 3 = 1 := by decide +kernel

omit [Fintype ι] in
private theorem vanishing_power {s : Finset ι} {k : ℕ}
    (e : Fin k ≃ s) (p : Equiv.Perm ι) (h : ∀ i, i ∈ s ↔ p i ∈ s) (n : ℕ)
    (pow : (e.symm.permCongr (p.subtypeEquiv h)) ^ n = 1) :
    ∀ i ∈ s, (p ^ n) i = i := by
  have step := MassProfile.restricted_power e p h
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  rw [← show (e j).val = i from congrArg Subtype.val hj,← step, pow]
  rfl

theorem fixed_complement_of_three (rank : Fintype.card ι = 5)
    (deg : Module.finrank ℚ m.K = 3) :
    ∀ (σ : G) i, i ∈ m.orbitᶜ → m.q (m.π σ i) = m.q i := by
  let := m.finite
  let := m.galois
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(m.orbitᶜ : Finset ι) = 2 by
    rw [Fintype.card_coe,Finset.card_compl,rank,m.card_orbit,deg])).symm
  intro σ i hi
  have p := vanishing_power e _ (m.complement_stable σ) 2 (order_two _) i hi
  have g := aut_pow_finrank _ (m.qmem i) σ
  rw [deg,m.qaction,map_pow,pow_succ',Equiv.Perm.mul_apply,p,Complex.ofReal_inj] at g
  exact g

/-- No rank-five deficit can have a cubic dimension field. -/
theorem cubic (rank : Fintype.card ι = 5) (deg : Module.finrank ℚ m.K = 3) :
    1 ≤ m.a m.unit :=
  m.of_fixed_complement deg (Or.inr rfl) (m.fixed_complement_of_three rank deg)


private theorem double_transposition (rank : Fintype.card ι = 5)
    (deg : Module.finrank ℚ m.K = 2) (σ : G) {i : ι} (hi : i ∈ m.orbitᶜ)
    (move : m.q (m.π σ i) ≠ m.q i) :
    m.π σ m.unit ≠ m.unit ∧ ∀ j, m.π σ (m.π σ j) = j := by
  let := m.finite
  let := m.galois
  have nu : m.π σ m.unit ≠ m.unit := by
    intro h
    have f : σ (m.x m.unit : ℂ) = (1 : G) (m.x m.unit : ℂ) := by rw [m.xaction,h]; rfl
    have e := aut_eq_of_generator _ m.field_eq f _ (m.qmem i)
    rw [m.qaction,AlgEquiv.one_apply,Complex.ofReal_inj] at e
    exact move e
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(m.orbitᶜ : Finset ι) = 3 by
    rw [Fintype.card_coe,Finset.card_compl,rank,m.card_orbit,deg])).symm
  have p := vanishing_power e _ (m.complement_stable σ)
  refine ⟨nu,fun j => ?_⟩
  rw [← Equiv.Perm.mul_apply,← sq]
  by_cases hj : j ∈ m.orbit
  · exact m.π_pow_on_orbit deg σ hj

  rcases order_three (e.symm.permCongr ((m.π σ).subtypeEquiv (m.complement_stable σ))) with a|a
  · exact p 2 a j (Finset.mem_compl.mpr hj)
  have three := p 3 a i hi
  have two := aut_pow_finrank _ (m.qmem i) σ
  rw [deg,m.qaction,map_pow] at two
  apply False.elim
  apply move
  have h := congrArg σ two
  rw [m.qaction,m.qaction,← Equiv.Perm.mul_apply,← pow_succ',three,Complex.ofReal_inj] at h
  exact h.symm


/-- On the complement of a transposed pair, one rational row remains. -/
private theorem third_row (rank : Fintype.card ι = 5)
    (deg : Module.finrank ℚ m.K = 2) {i j : ι} (hi : i ∈ m.orbitᶜ)
    (hj : j ∈ m.orbitᶜ) (ne : j ≠ i) :
    ∃ k, k ∈ m.orbitᶜ ∧ k ≠ i ∧ k ≠ j ∧ ∀ l ∈ m.orbitᶜ, l = i ∨ l = j ∨ l = k := by
  have eq : ((m.orbitᶜ.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne,hj⟩),Finset.card_erase_of_mem hi,
      Finset.card_compl,m.card_orbit,rank,deg]
  obtain ⟨k,eq⟩ := Finset.card_eq_one.mp eq
  have h (l : ι) : l ≠ j ∧ l ≠ i ∧ l ∈ m.orbitᶜ ↔ l = k := by
    rw [← Finset.mem_singleton,← eq,Finset.mem_erase,Finset.mem_erase]
  obtain ⟨a,b,c⟩ := (h k).mpr rfl
  exact ⟨k,c,b,a,fun l hl => or_iff_not_imp_left.mpr fun li =>
    or_iff_not_imp_left.mpr fun lj => (h l).mp ⟨lj,li,hl⟩⟩

/-- Separation of ordered pairs suffices to recognize the Galois rows. -/
def Separated : Prop :=
  ∀ i j, m.x i = m.x j → m.q i = m.q j → i = j


theorem separated_of_complement
    (h : ∀ i ∈ m.orbitᶜ, ∀ j ∈ m.orbitᶜ, m.q i = m.q j → i = j) : m.Separated := by
  intro i j ex eq
  by_cases a : i ∈ m.orbit
  · exact m.x_unique a ex
  by_cases b : j ∈ m.orbit
  · exact (m.x_unique b ex.symm).symm
  exact h i (Finset.mem_compl.mpr a) j (Finset.mem_compl.mpr b) eq

private theorem fixed_third (σ : G) {i k : ι} (hk : k ∈ m.orbitᶜ)
    (ki : k ≠ i) (kj : k ≠ m.π σ i)
    (all : ∀ l ∈ m.orbitᶜ, l = i ∨ l = m.π σ i ∨ l = k)
    (two : ∀ j, m.π σ (m.π σ j) = j) (move : m.q (m.π σ i) ≠ m.q i) :
    m.Separated ∧ ∀ τ, m.π τ k = k := by
  let := m.galois
  have fk : m.π σ k = k := by
    rcases all _ ((m.complement_stable σ k).mp hk) with h|h|h
    · exact (kj ((two k).symm.trans (congrArg _ h))).elim
    · exact (ki ((m.π σ).injective h)).elim
    · exact h

  have qki : m.q k ≠ m.q i := by
    intro eq
    have g := congrArg (fun r : ℝ => σ (r : ℂ)) eq
    simp only [m.qaction,fk,Complex.ofReal_inj] at g
    exact move (g.symm.trans eq)
  have qkj : m.q k ≠ m.q (m.π σ i) := by
    intro eq
    have g := congrArg (fun r : ℝ => σ (r : ℂ)) eq
    simp only [m.qaction,fk,two,Complex.ofReal_inj] at g
    exact qki g
  refine ⟨m.separated_of_complement ?_,fun τ => ?_⟩
  · intro u hu v hv eq
    rcases all u hu with rfl|rfl|rfl <;> rcases all v hv with rfl|rfl|rfl <;> grind
  · have g := aut_comm_of_abelian _ (m.qmem k) σ τ
    rw [m.qaction,m.qaction,m.qaction,fk,m.qaction,Complex.ofReal_inj] at g
    rcases all _ ((m.complement_stable τ k).mp hk) with h|h|h
    · rw [h] at g
      exact (move g).elim
    · rw [h,two] at g
      exact (move g.symm).elim
    · exact h

theorem mass_of_fixed {k : ι} (fix : ∀ σ, m.π σ k = k) : m.q k ≤ m.x k := by
  have h : 1 ≤ m.a k := by
    simpa using m.ratio_product (s := {k}) (fun σ i => by
      rw [Finset.mem_singleton,Finset.mem_singleton,← (m.π σ).injective.eq_iff (a := i)
        (b := k),fix])
  exact (one_le_div (m.qpos _)).mp h


/-- The two-pair numbering forced by a quadratic deficit. -/
theorem ordered_quadratic_rows (rank : Fintype.card ι = 5) (deg : Module.finrank ℚ m.K = 2)
    (lt : m.a m.unit < 1) :
    m.Separated ∧ ∃ (e : Fin 5 ≃ ι) (σ : G), e 0 = m.unit ∧
      (∀ j, m.π σ (e j) = e ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) j)) ∧
      m.q (e 2) < m.q (e 3) ∧
      e 2 ∈ m.orbitᶜ ∧
      (∀ τ : G, m.π τ (e 4) = e 4) ∧
      m.x (e 0) + m.x (e 1) ≤ 1 - m.q (e 4) := by
  have move : ∃ (σ : G) (i : ι), i ∈ m.orbitᶜ ∧ m.q (m.π σ i) ≠ m.q i := by
    by_contra! inv
    exact lt.not_ge (m.of_fixed_complement deg (Or.inl rfl) inv)
  obtain ⟨σ,i,hi,h⟩ := move
  have hj := (m.complement_stable σ i).mp hi
  obtain ⟨nu,two⟩ := m.double_transposition rank deg σ hi h
  obtain ⟨i,hi,lt⟩ : ∃ i ∈ m.orbitᶜ, m.q i < m.q (m.π σ i) := by
    rcases h.lt_or_gt with g|g
    · exact ⟨_,hj,by rw [two]; exact g⟩
    · exact ⟨i,hi,g⟩
  have hj := (m.complement_stable σ i).mp hi
  have h := lt.ne'
  obtain ⟨k,hk,ki,kj,all⟩ := m.third_row rank deg hi hj (fun ne => h (congrArg _ ne))
  obtain ⟨sep,fix⟩ := m.fixed_third σ hk ki kj all two h

  have pair : m.orbit = {m.unit, m.π σ m.unit} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.insert_subset m.unit_mem (Finset.singleton_subset_iff.mpr
        ((m.orbit_stable σ _).mp m.unit_mem))
    · rw [m.card_orbit,deg,Finset.card_insert_of_notMem (by simpa using nu.symm),
        Finset.card_singleton]
  let r : Fin 5 → ι := ![m.unit,m.π σ m.unit,i,m.π σ i,k]
  have onto : Function.Surjective r := by
    intro l
    by_cases hl : l ∈ m.orbit
    · rw [pair,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    rcases all l (Finset.mem_compl.mpr hl) with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_surjective_and_card r).mpr
    ⟨onto,by rw [Fintype.card_fin,rank]⟩)
  refine ⟨sep,e,σ,rfl,?_,lt,hi,fix,?_⟩
  · intro j
    fin_cases j
    · rfl
    · exact two _
    · rfl
    · exact two _
    · exact fix σ
  · have a := (e.sum_comp m.x).trans m.xsum
    simp [Fin.sum_univ_succ] at a
    have b : m.q (e 4) ≤ m.x (e 4) := m.mass_of_fixed fix
    linarith [m.xpos (e 2),m.xpos (e 3)]


theorem quadratic_rows (rank : Fintype.card ι = 5) (deg : Module.finrank ℚ m.K = 2)
    (lt : m.a m.unit < 1) :
    m.Separated ∧ ∃ (e : Fin 5 ≃ ι) (σ : G), e 0 = m.unit ∧
      (∀ j, m.π σ (e j) = e ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) j)) ∧
      m.x (e 0) + m.x (e 1) ≤ 1 - m.q (e 4) := by
  obtain ⟨s,e,σ,h,r,_,_,_,v⟩ := m.ordered_quadratic_rows rank deg lt
  exact ⟨s,e,σ,h,r,v⟩

theorem numbering (rank : Fintype.card ι = 5) :
    ∃ e : Fin 5 ≃ ι, e 0 = m.unit := by
  let w := Fintype.equivFinOfCardEq rank
  exact ⟨(Equiv.swap 0 (w m.unit)).trans w.symm,by simp⟩

/-- If at least four ordinary weights are vacuum conjugates then all
ordinary weights have multiplicity one. -/
theorem x_injective (rank : Fintype.card ι = 5) (deg : 4 ≤ Module.finrank ℚ m.K) :
    Function.Injective m.x := by
  intro i j e
  by_cases hi : i ∈ m.orbit
  · exact m.x_unique hi e
  by_cases hj : j ∈ m.orbit
  · exact (m.x_unique hj e.symm).symm
  have c : (m.orbitᶜ : Finset ι).card ≤ 1 := by
    rw [Finset.card_compl,rank,m.card_orbit]
    omega
  exact Finset.card_le_one.mp c _ (Finset.mem_compl.mpr hi) _ (Finset.mem_compl.mpr hj)


/-- A quartic numbering with the isolated rational row in last position. -/
theorem quartic_rows (rank : Fintype.card ι = 5) (deg : Module.finrank ℚ m.K = 4) :
    ∃ e : Fin 5 ≃ ι, e 0 = m.unit ∧ (∀ σ, m.π σ (e 4) = e 4) ∧
      ∀ i, i ≠ 4 → e i ∈ m.orbit := by
  obtain ⟨f,u⟩ := m.numbering rank
  have card : (m.orbitᶜ : Finset ι).card = 1 := by
    rw [Finset.card_compl,rank,m.card_orbit,deg]
  obtain ⟨i,h⟩ := Finset.card_eq_one.mp card
  have hi : i ∈ m.orbitᶜ := by simp [h]
  have ne : 0 ≠ f.symm i := by
    intro eq
    rw [← f.apply_symm_apply i,← eq,u] at hi
    exact Finset.mem_compl.mp hi m.unit_mem
  let e := (Equiv.swap 4 (f.symm i)).trans f
  have four : e 4 = i := by simp [e]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [show e 0 = _ from Equiv.trans_apply _ _ _,Equiv.swap_apply_of_ne_of_ne (by decide) ne,u]
  · intro σ
    rw [four]
    have a := (m.complement_stable σ i).mp hi
    simpa only [h,Finset.mem_singleton] using a
  · intro j hj
    by_contra h'
    have g := Finset.mem_compl.mpr h'
    rw [h,Finset.mem_singleton,← four] at g
    exact hj (e.injective g)

end MassProfile
end CatLib.RankFive
