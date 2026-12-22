/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:46:56 +08:00
-/
module

public import CatLib.Models.WZW.Fields.OrbitRow

/-! # The adjoint orbit in simply laced types

For the highest root the affine correction contributes precisely on the
top level. All remaining roots obey the finite simple-wall rule.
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
open ShortOrbit
local notation "θ" => (fun i => (t.adjointLabel i : ℤ))

structure AdjointOrbit (t : DynkinType) (d : J → Fin t.rank → ℤ) : Prop where
  inj : ∀ i j, d i = d j → i = j
  stable : ∀ i j, ∃ u, d j - d j i • t.cartan i = d u
  lower : ∀ j i, -1 ≤ d j i ∨ d j = -t.cartan i
  level : ∀ j, t.signedLevel (d j) ≤ 1 ∨ d j = fun i => (t.adjointLabel i : ℤ)
  dominant : ∀ j, (∀ i, 0 ≤ d j i) → d j = fun i => (t.adjointLabel i : ℤ)

namespace AdjointOrbit

def lost (a : Weight t k) (x : Fin t.rank → ℤ) :=
  crosses a x ∨ (t.level a.val = k ∧ x = θ)

theorem highest (a c : Weight t k) :
    (C₀).repr (t.shiftedRow k ((Z) θ + a.shifted)) c =
      (if c.degree = a.degree + θ then 1 else 0) -
      (if c = a ∧ lost a θ then 1 else 0) := by
  have r : ¬ crosses a θ := by
    rintro ⟨i,p,_⟩
    have u := congrFun p i
    rw [Pi.neg_apply,cartan_diag] at u
    change (t.adjointLabel i : ℤ) = -2 at u
    omega
  have s : t.signedLevel θ = 2 := (t.signedLevel_cast _).trans (by rw [level_adjointLabel]; rfl)
  have l : t.signedLevel a.degree = t.level a.val := t.signedLevel_cast _
  rw [OrbitRow.shift]
  rcases a.property.eq_or_lt with e|e
  · let b : Weight t (k+2) := ⟨a.val+t.adjointLabel,by rw [level_add,level_adjointLabel,e]⟩
    have d : a.degree + θ = b.degree := by ext i; simp [Weight.degree,b]
    have ne : c.degree ≠ a.degree + θ := by
      intro p
      have u := congrArg t.signedLevel p
      rw [map_add,s,l,e] at u
      have m : t.signedLevel c.degree = t.level c.val := t.signedLevel_cast _
      have := c.property
      omega
    rw [ite_eq_right ne,add_comm θ,d,OrbitRow.row,
      show (Z) b.degree + t.weylVector = t.shiftWeight b.val from b.shifted_eq.symm,
      shiftedRow_shiftWeight,t.character_second_pair k a b e rfl,
      ← characterBasis_apply,map_neg,Finsupp.neg_apply,Basis.repr_self,Finsupp.single_apply]
    simp [lost,e,eq_comm]
  rw [OrbitRow.eval _ (fun i => by
    change -1 ≤ (t.adjointLabel i : ℤ) + a.val i
    omega) (by rw [map_add,s,l]; omega),add_comm θ]
  simp [lost,r,e.ne,eq_comm]

variable {d : J → Fin t.rank → ℤ} (h : AdjointOrbit t d)
include h

theorem coefficient (a c : Weight t k) :
    (C₀).repr (series k d * (C₀) a) c =
      ((univ.filter fun j => c.degree = a.degree + d j).card : ℂ) -
      ((univ.filter fun j => c = a ∧ lost a (d j)).card : ℂ) := by
  have f (j) : (C₀).repr (t.shiftedRow k ((Z) (d j) + a.shifted)) c =
      (if c.degree = a.degree + d j then 1 else 0) -
      (if c = a ∧ lost a (d j) then 1 else 0) := by
    by_cases p : d j = θ
    · rw [p,highest]
    rw [fold_regular a c j ((h.level j).resolve_right p) (h.lower j)]
    simp [lost,p]
  rw [translate_of_perm (OrbitRow.permute d (fun _ _ => h.inj _ _) h.stable),
    map_sum,Finsupp.finsetSum_apply]
  simp_rw [f]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp

theorem expansion {b : Weight t k} (e : b.degree = θ) : Expansion b d lost :=
  ⟨fun j p => Or.inr ((h.dominant j p).trans e.symm),h.coefficient⟩

def wallCount (t : DynkinType) (d : J → Fin t.rank → ℤ) (x : Fin t.rank → ℕ) (top : Bool) :=
  (univ.filter fun j => (∃ i, d j = -t.cartan i ∧ x i = 0) ∨
    (top = true ∧ d j = fun i => (t.adjointLabel i : ℤ))).card

theorem diagonal {b : Weight t k} (e : b.degree = θ) (p : b ≠ O)
    (l : 1 ≤ k) (a : Weight t k) (u : Bool) (r : t.level a.val = k ↔ u = true)
    (c : wallCount t d a.val u ≠ wallCount t d 0 false) : mult b a a ≠ 0 := by
  apply (h.expansion e).diagonal a p
  have o : t.level 0 ≠ k := by
    rw [show t.level 0 = 0 by simp [DynkinType.level]]
    omega
  simpa only [lost,crosses,r,o,wallCount,Bool.false_eq_true,false_and,or_false,
    show (O).val = 0 from rfl] using c

end AdjointOrbit
end CatLib.WZW
