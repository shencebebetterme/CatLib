/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:09:15 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterShift
public import CatLib.Models.WZW.Fields.FusionSupport

/-! # Short Weyl orbits at finite level

Translate alternants by a Weyl-invariant family of weights. Each move stays
below the affine wall. Crossing a simple wall is allowed for the negative
simple root and contributes minus one on the diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType Finset Module QuantumGroup.Lusztig WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {t : DynkinType} {k : ℕ} {J : Type} [Fintype J]
local notation "O" => Weight.vacuum t k
local notation "Z" => Equiv.symm (dynkinCoordinates t)
local notation "C₀" => t.characterBasis k

structure ShortOrbit (b : Weight t k) (d : J → Fin t.rank → ℤ) : Prop where
  perm : ∀ w : t.WeylGroup, ∃ e : Equiv.Perm J,
    ∀ j, t.onLattice w ((Z) (d j)) = (Z) (d (e j))
  level : ∀ j, t.signedLevel (d j) ≤ 1
  lower : ∀ j i, -1 ≤ d j i ∨ d j = -t.cartan i
  dominant : ∀ j, (∀ i, 0 ≤ d j i) → d j = 0 ∨ d j = b.degree

namespace ShortOrbit
variable {b : Weight t k} {d : J → Fin t.rank → ℤ} (h : ShortOrbit b d)

def series (k : ℕ) (d : J → Fin t.rank → ℤ) (a : Weight t k) : ℂ :=
  ∑ j, t.phase k a ((Z) (d j))

theorem translate_of_perm
    (perm : ∀ w : t.WeylGroup, ∃ e : Equiv.Perm J,
      ∀ j, t.onLattice w ((Z) (d j)) = (Z) (d (e j))) (a : Weight t k) :
    series k d * (C₀) a = ∑ j, t.shiftedRow k ((Z) (d j) + a.shifted) := by
  have eq : ∑ j, t.translatedSum ((Z) (d j)) a.shifted =
      ∑ j, t.translatedSum 0 ((Z) (d j) + a.shifted) := by
    unfold translatedSum
    rw [sum_comm, sum_comm (s := univ (α := J))]
    refine sum_congr rfl fun w _ => ?_
    obtain ⟨e,p⟩ := perm w
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun j _ => ?_
    rw [zero_add,← p]
    congr 1
    apply Subtype.ext
    exact (map_add w.val _ _).symm
  funext c
  rw [Pi.mul_apply,series,t.characterBasis_apply,t.character_alcove,
    ← mul_div_assoc,sum_mul,Finset.sum_apply]
  simp_rw [← t.eval_translatedSum k _ a c]
  rw [← mul_sum,← map_sum,eq]
  simp only [shiftedRow,map_sum,mul_sum,sum_div]

include h in
theorem translate (a : Weight t k) :
    series k d * (C₀) a = ∑ j, t.shiftedRow k ((Z) (d j) + a.shifted) := translate_of_perm h.perm a

def crosses (a : Weight t k) (x : Fin t.rank → ℤ) : Prop :=
  ∃ i, x = -t.cartan i ∧ a.val i = 0

omit [Fintype J] in
theorem fold_regular (a c : Weight t k) (j : J)
    (level : t.signedLevel (d j) ≤ 1)
    (lower : ∀ i, -1 ≤ d j i ∨ d j = -t.cartan i) :
    (C₀).repr (t.shiftedRow k ((Z) (d j) + a.shifted)) c =
      (if c.degree = a.degree + d j then 1 else 0) -
      (if c = a ∧ crosses a (d j) then 1 else 0) := by
  by_cases p : crosses a (d j)
  · obtain ⟨i,r,u⟩ := p
    have ne : c.degree ≠ a.degree + d j := by
      intro e
      have m := congrFun e i
      rw [r,Pi.add_apply,Pi.neg_apply,cartan_diag] at m
      change (c.val i : ℤ) = (a.val i : ℤ) + -2 at m
      omega
    have e : (Z) (d j) + a.shifted =
        t.onLattice (t.weylEquiv (t.wordEval [i])) a.shifted := by
      apply t.dynkinCoordinates.injective
      rw [coordinates_add,Equiv.apply_symm_apply,t.onLattice_word 0,degree_cons,degree_nil]
      change d j + t.dynkinCoordinates a.shifted =
        t.dynkinCoordinates a.shifted - t.dynkinCoordinates a.shifted i • t.cartan i
      rw [r,a.coordinates_shifted,u,Nat.cast_zero,zero_add,one_smul,sub_eq_add_neg,add_comm]
    have p : crosses a (d j) := ⟨i,r,u⟩
    rw [ite_eq_right ne,e,shiftedRow_reflect,shiftedRow_shifted,
      map_neg,Finsupp.neg_apply,Basis.repr_self,Finsupp.single_apply]
    simp [p,eq_comm]
  have hz : ∀ i, 0 ≤ t.dynkinCoordinates ((Z) (d j) + a.shifted) i := by
    intro i
    rw [coordinates_add,Pi.add_apply,Equiv.apply_symm_apply,Weight.coordinates_shifted]
    rcases lower i with l|r
    · omega
    have m : a.val i ≠ 0 := fun g => p ⟨i,r,g⟩
    rw [r,Pi.neg_apply,cartan_diag]
    omega
  rw [shiftedRow_repr _ _ _ hz (shiftedRow_bound _ _ _ _ level),
    ite_eq_right (show ¬(c = a ∧ crosses a (d j)) from fun g => p g.2),sub_zero]
  have e : (Z) (d j) + a.shifted = c.shifted ↔ c.degree = a.degree + d j := by
    rw [Weight.shifted_eq,Weight.shifted_eq,← add_assoc,add_left_inj,add_comm]
    change (Z) a.degree + (Z) (d j) = (Z) c.degree ↔ _
    rw [← lattice_add,Equiv.apply_eq_iff_eq,eq_comm]
  exact if_congr e rfl rfl

include h in
omit [Fintype J] in
theorem fold (a c : Weight t k) (j : J) :
    (C₀).repr (t.shiftedRow k ((Z) (d j) + a.shifted)) c =
      (if c.degree = a.degree + d j then 1 else 0) -
      (if c = a ∧ crosses a (d j) then 1 else 0) := fold_regular a c j (h.level j) (h.lower j)

include h

theorem coefficient (a c : Weight t k) :
    (C₀).repr (series k d * (C₀) a) c =
      ((univ.filter fun j => c.degree = a.degree + d j).card : ℂ) -
      ((univ.filter fun j => c = a ∧ crosses a (d j)).card : ℂ) := by
  rw [h.translate,map_sum,Finsupp.finsetSum_apply]
  simp_rw [h.fold]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp

omit h

/-- An orbit character with diagonal losses, supported at only two labels. -/
structure Expansion (b : Weight t k) (d : J → Fin t.rank → ℤ)
    (loss : Weight t k → (Fin t.rank → ℤ) → Prop) : Prop where
  dominant : ∀ j, (∀ i, 0 ≤ d j i) → d j = 0 ∨ d j = b.degree
  coefficient : ∀ a c : Weight t k, (C₀).repr (series k d * (C₀) a) c =
    ((univ.filter fun j => c.degree = a.degree + d j).card : ℂ) -
    ((univ.filter fun j => c = a ∧ loss a (d j)).card : ℂ)

namespace Expansion
variable {loss : Weight t k → (Fin t.rank → ℤ) → Prop} (g : Expansion b d loss)
include g

/-- The vacuum determines the two possibly nonzero coefficients of the orbit sum. -/
theorem action (a c : Weight t k) (hb : b ≠ O) :
    (C₀).repr (series k d * (C₀) a) c =
      (C₀).repr (series k d * (C₀) O) O * (if a = c then 1 else 0) +
      (C₀).repr (series k d * (C₀) O) b * t.verlinde k b a c := by
  let f := series k d * (C₀) O
  have v : (C₀) O = 1 := by rw [characterBasis_apply,character_vacuum]
  have e : series k d = (C₀).repr f O • (C₀) O + (C₀).repr f b • (C₀) b := by
    have eq : series k d = f := by simp [f,v]
    rw [eq]
    apply (C₀).repr.injective
    ext x
    simp only [map_add,map_smul,Basis.repr_self,Finsupp.add_apply,Finsupp.smul_apply,
      Finsupp.single_apply,smul_eq_mul]
    by_cases hx : x = O
    · simp [hx,hb]
    by_cases hy : x = b
    · simp [hy,Ne.symm hb]
    have u : (O).degree = 0 := by ext i; simp [Weight.degree,Weight.vacuum]
    have ne (j) : x.degree ≠ (O).degree + d j := by
      rw [u,zero_add]
      intro r
      rcases g.dominant j (by rw [← r]; exact fun i => Int.natCast_nonneg _) with m|m
      · exact hx (Weight.degree_injective (r.trans (m.trans u.symm)))
      exact hy (Weight.degree_injective (r.trans m))
    unfold f
    rw [g.coefficient]
    simp [ne,hx,Ne.symm hx,Ne.symm hy]
  change _ = (C₀).repr f O * _ + (C₀).repr f b * _
  conv => lhs; rw [e,add_mul,smul_mul_assoc,smul_mul_assoc]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [← verlinde,← verlinde,verlinde_vacuum]

theorem shift {a c : Weight t k} (hb : b ≠ O) (ne : c ≠ a)
    (j : J) (e : c.degree = a.degree + d j) : mult b a c ≠ 0 := by
  rw [mult_ne]
  intro z
  have r := g.action a c hb
  rw [g.coefficient,ite_eq_right (Ne.symm ne),z,mul_zero,mul_zero,add_zero] at r
  simp only [ne,false_and,filter_false,card_empty,Nat.cast_zero,sub_zero,Nat.cast_eq_zero,
    card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies] at r
  exact r e

theorem diagonal (a : Weight t k) (hb : b ≠ O)
    (q : (univ.filter fun j => loss a (d j)).card ≠
      (univ.filter fun j => loss O (d j)).card) : mult b a a ≠ 0 := by
  rw [mult_ne]
  intro z
  have r := g.action a a hb
  rw [g.coefficient,g.coefficient O O,ite_eq_left rfl,z,mul_zero,add_zero,mul_one] at r
  simp only [left_eq_add,eq_self,true_and,sub_right_inj,Nat.cast_inj] at r
  exact q r

end Expansion
include h

theorem expansion : Expansion b d crosses := ⟨h.dominant,h.coefficient⟩

/-- The vacuum determines the two possibly nonzero coefficients of the orbit sum. -/
theorem action (a c : Weight t k) (hb : b ≠ O) :
    (C₀).repr (series k d * (C₀) a) c =
      (C₀).repr (series k d * (C₀) O) O * (if a = c then 1 else 0) +
      (C₀).repr (series k d * (C₀) O) b * t.verlinde k b a c := h.expansion.action a c hb

theorem shift {a c : Weight t k} (hb : b ≠ O) (ne : c ≠ a)
    (j : J) (e : c.degree = a.degree + d j) : mult b a c ≠ 0 := h.expansion.shift hb ne j e

theorem diagonal (a : Weight t k) (hb : b ≠ O) (j : J)
    (p : crosses O (d j)) (q : ¬crosses a (d j)) :
    mult b a a ≠ 0 := by
  apply h.expansion.diagonal a hb
  apply (card_lt_card (s := univ.filter fun i => crosses a (d i))
    (t := univ.filter fun i => crosses O (d i)) ?_).ne
  refine ⟨?_,fun w => q (mem_filter.mp (w (mem_filter.mpr
    ⟨mem_univ j,p⟩))).2⟩
  intro i hi
  obtain ⟨u,l,_⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,u,l,rfl⟩

end ShortOrbit
end CatLib.WZW
