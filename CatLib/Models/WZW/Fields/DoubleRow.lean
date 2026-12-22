/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:15:27 +08:00
-/
module

public import CatLib.Models.WZW.Fields.OrbitRow

/-! # Comparing two summands by an orbit of doubled weights -/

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

namespace DoubleRow
open OrbitRow
local notation "I" => Fin t.rank
local notation "P" => I → ℤ

def entry (a c : Weight t k) (d : P) :=
  (C₀).repr (row (t := t) k (d + a.degree)) c

theorem fold (a c : Weight t k) (d : P) (i : I) (u : P)
    (e : d - (d i + a.degree i + 1) • t.cartan i = u) :
    entry a c d = -entry a c u := by
  unfold entry
  rw [reflected _ (some i),reflect,Pi.add_apply,add_sub_right_comm,e]
  simp [sign]

theorem eval (a c : Weight t k) (d : P) (lo : ∀ i, -1 ≤ d i + a.degree i)
    (l : t.signedLevel d ≤ 2) (b : t.level a.val ≤ 2) (hk : 3 ≤ k) :
    entry a c d = if d + a.degree = c.degree then 1 else 0 := by
  have q : t.signedLevel a.degree = t.level a.val := signedLevel_cast _ _
  exact OrbitRow.eval (d + a.degree) lo (by rw [map_add,q]; omega) c

theorem absent (a c : Weight t k) (h : a = O ∨ a = c) (d : P) (i : I) (p : d i < 0)
    (lo : ∀ l, -1 ≤ d l + a.degree l)
    (l : t.signedLevel d ≤ 2) (b : t.level a.val ≤ 2) (hk : 3 ≤ k) :
    entry a c d = 0 := by
  rw [eval a c d lo l b hk,ite_eq_right_iff]
  intro e
  have q := congrFun e i
  rw [Pi.add_apply] at q
  rcases h with rfl|rfl <;> simp [Weight.degree,Weight.vacuum] at q <;> omega

theorem off (a : Weight t k) (d : P) (i : I) (p : d i ≠ 0)
    (lo : ∀ l, -1 ≤ d l + a.degree l)
    (l : t.signedLevel d ≤ 2) (b : t.level a.val ≤ 2) (hk : 3 ≤ k) :
    entry a a d = 0 := by
  rw [eval a a d lo l b hk,ite_eq_right_iff]
  intro e
  exact (p (congrFun (add_eq_right.mp e) i)).elim

theorem series (a c : Weight t k) (d : J → P)
    (perm : ∀ w : t.WeylGroup, ∃ e : Equiv.Perm J,
      ∀ j, t.onLattice w ((Z) (d j)) = (Z) (d (e j))) :
    (C₀).repr (ShortOrbit.series k (fun i => d i + d i) * (C₀) a) c =
      ∑ i, entry a c (d i + d i) := by
  have p (w : t.WeylGroup) : ∃ e : Equiv.Perm J, ∀ j,
      t.onLattice w ((Z) (d j + d j)) = (Z) (d (e j) + d (e j)) := by
    obtain ⟨e,h⟩ := perm w
    refine ⟨e,fun j => ?_⟩
    rw [lattice_add,lattice_add,← h]
    exact Subtype.ext (map_add w.val _ _)
  rw [ShortOrbit.translate_of_perm p,map_sum,Finsupp.finsetSum_apply]
  exact sum_congr rfl fun j _ => by rw [shift]; rfl

theorem compare (a y x : Weight t k) (f : Weight t k → ℂ) (δ : ℂ)
    (v : ∀ c, (C₀).repr (f * (C₀) O) c =
      (if y = c then 1 else 0) - (if a = c then 1 else 0) + δ * (if O = c then 1 else 0))
    (d : (C₀).repr (f * (C₀) x) x = δ) :
    mult y x x = mult a x x := by
  have e : f = (C₀) y - (C₀) a + δ • (C₀) O := by
    apply (C₀).repr.injective
    ext c
    have m := v c
    rw [show (C₀) O = 1 by rw [characterBasis_apply,character_vacuum],mul_one] at m
    simpa only [map_add,map_sub,map_smul,Basis.repr_self,Finsupp.add_apply,
      Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul] using m
  rw [e,add_mul,sub_mul,smul_mul_assoc,map_add,map_sub,map_smul,Finsupp.add_apply,
    Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,← verlinde,← verlinde,
    ← verlinde,verlinde_vacuum,ite_eq_left rfl,mul_one,add_eq_right,sub_eq_zero,
    ← mult_cast,← mult_cast] at d
  exact_mod_cast d

end DoubleRow
end CatLib.WZW
