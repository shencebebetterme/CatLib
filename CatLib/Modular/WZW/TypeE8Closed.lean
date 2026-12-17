/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:13:51 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Count
public import CatLib.Modular.WZW.TypeE8Closure

/-! # From solved E₈ adjoint rows to tensor closure

The weighted character comparison forces wall traces to vanish and
each admissible root step to split. At level two the formal diagonal
coefficient vanishes. An outer summand of nonzero trace therefore
requires an ordinary summand with the same folded label.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory MonoidalCategory Limits DynkinType Finset
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "L" => Weight E₈ k

namespace Solved
variable {hk} {a : Weight E₈ k} (h : Solved hk a)
include h

theorem wall : Weight.WallSummandsVanish (K) a (V) := by
  rintro x hx ⟨p⟩
  obtain ⟨r⟩ := row_nonempty hk a
  have ne : x ≠ closedLabel a := by
    rintro rfl
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le a.property)) hx
  let u := x.closedVector (K)
  have hu : p.i.hom.val.hom.hom u ≠ 0 := by
    intro eq
    apply (x.closedVector_highest (K)).ne_zero
    have w := congrArg (fun f : x.closedModule (K) ⟶ x.closedModule (K) =>
      f.hom.val.hom.hom u) p.retract
    change p.r.hom.val.hom.hom (p.i.hom.val.hom.hom u) = u at w
    exact w.symm.trans (by rw [eq,map_zero])
  obtain ⟨i,rfl⟩ := r.label_of_highest x ((x.closedVector_highest (K)).map p.i.hom hu)
  apply probeDifference_wall (K) a (V) r.label i hx
  rw [← r.diff_eq _ (r.off _ ne)]
  exact h _ _

theorem edge (c : L) (j : Bool × Fin 120) (hj : c.degree = a.degree + step j) :
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule)) := by
  obtain ⟨r⟩ := row_nonempty hk a
  have ne := ne_of_step a (closedLabel c) j hj
  have eq := h r (closedLabel c)
  rw [r.diff_eq _ (r.off _ ne)] at eq
  obtain ⟨i,hi⟩ := occurs_of_probeDifference (K) a (V) r.label c
    (by rw [adjoint_edge hk a c j hj]; exact one_ne_zero) eq
  exact r.hit_retract c i hi (fun u => ne (hi.symm.trans (r.outer_label i u)))

theorem diagonal (r : Row hk a) (i : Fin r.n) (hi : r.Outer i)
    (hv : E₈.verlinde k (V) a a = 0) (hn : E₈.probeValue k (r.obj i) 0 ≠ 0) :
    Nonempty (Retract a.integrableModule (a.integrableModule ⊗ (V).integrableModule)) := by
  by_contra nr
  have off (j : Fin r.n) (ne : j ≠ i) : r.label j ≠ closedLabel a := by
    intro e
    exact nr (r.hit_retract a j e (fun hj => ne (r.outer_unique j hj hi)))
  have eq := h r (closedLabel a)
  rw [Row.diff,sum_eq_single_of_mem i (mem_univ _)
    (fun j _ ne => ite_eq_right (off j ne)),ite_eq_left (r.outer_label i hi)] at eq
  simp only [closedLabel_injective.eq_iff,sum_ite_eq',mem_univ,ite_true,hv,zero_mul,
    mul_zero,sub_zero] at eq
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') hn) eq

end Solved

theorem diagonal_two (he : k = 2) (a : L) (ha : E₈.level a.val = k) :
    E₈.verlinde k (V) a a = 0 := by
  rw [adjoint_verlinde_self,ite_eq_left ha]
  suffices (univ.filter fun i => a.val i ≠ 0).card = 1 by simp [this]
  subst k
  rcases level_two_labels a with e|e|e
  · rw [e] at ha
    simp [Weight.vacuum,level] at ha
  · rw [e,adjoint_val]
    decide +kernel
  · rw [e]
    decide +kernel

variable (h : ∀ a : Weight E₈ k, Solved hk a)
include h

theorem diagonalRetracts_of_solved (he : k = 2) : DiagonalRetracts hk := by
  intro a ha n W d e i hi hn
  exact (h a).diagonal (ofDecomposition hk a W d e) i ⟨ha,hi⟩ (diagonal_two hk he a ha) hn

theorem adjointRetracts_of_solved : AdjointRetracts hk :=
  fun a c j e => (h a).edge c (true,j) e

theorem closed_of_solved : (E₈.longestAction k).SurvivingClosed :=
  survivingClosed hk _ (fun a => (h a).wall)
    (diagonalRetracts_of_solved hk h) (adjointRetracts_of_solved hk h)

end CatLib.WZW.TypeE8
