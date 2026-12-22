/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:34:13 +08:00
-/
module

public import CatLib.Models.WZW.Fields.OrbitRow

/-! # A long-root orbit test for constituents of the adjoint square -/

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

namespace OrbitRow
local notation "I" => Fin t.rank
local notation "P" => I → ℤ

def hit (t : DynkinType) (x : Fin t.rank → ℤ) (i : Option (Fin t.rank))
    (y : Fin t.rank → ℤ) : ℤ :=
  if reflect t x i = y then sign i else 0

def Good (t : DynkinType) (x : Fin t.rank → ℤ) :=
  (∀ i, -1 ≤ x i) ∧ t.signedLevel x ≤ 3

instance (x : P) : Decidable (Good t x) := by unfold Good; infer_instance

theorem hit_eq (x : P) (i : Option (I)) (c : Weight t k) (l : 2 ≤ k)
    (g : Good t (reflect t x i)) :
    (C₀).repr (row (t := t) k x) c = (hit t x i c.degree : ℂ) := by
  rw [reflected x i,map_smul,Finsupp.smul_apply,smul_eq_mul,
    eval _ g.1 (by have := g.2; omega),hit]
  split <;> simp

/-- The orbit sum has only the adjoint and the vector off the vacuum.
A second translation computes the coefficient at the selected target.
The highest root has to be handled separately on the second affine layer. -/
structure Test (t : DynkinType) (d : J → Fin t.rank → ℤ) (u : J → Option (Fin t.rank))
    (a v z : Fin t.rank → ℤ) (m : ℤ) : Prop where
  inj : ∀ i j, d i = d j → i = j
  stable : ∀ i j, ∃ r, d j - d j i • t.cartan i = d r
  regular : ∀ j, Good t (reflect t (d j) (u j))
  support : ∀ j, (∀ i, 0 ≤ reflect t (d j) (u j) i) →
    reflect t (d j) (u j) = 0 ∨ reflect t (d j) (u j) = a ∨ reflect t (d j) (u j) = v
  adjoint : ∑ j, hit t (d j) (u j) a = 1
  vector : ∑ j, hit t (d j) (u j) v = -1
  second : ∀ j, d j = a ∨ Good t (reflect t (d j + a) (u j))
  target : ∑ j, (if d j = a then (0:ℤ) else hit t (d j + a) (u j) z) = m

namespace Test
open ShortOrbit
variable {d : J → Fin t.rank → ℤ} {u : J → Option (Fin t.rank)} {m : ℤ}
  {a v z : Weight t k} (h : Test t d u a.degree v.degree z.degree m)

include h

theorem vacuum (l : 2 ≤ k) (c : Weight t k) :
    (C₀).repr (series k d) c = ((∑ j, hit t (d j) (u j) c.degree : ℤ) : ℂ) := by
  have e : (C₀) O = 1 := by rw [characterBasis_apply,character_vacuum]
  have p := translate_of_perm (permute d (fun _ _ => h.inj _ _) h.stable) (O)
  rw [e,mul_one] at p
  rw [p,map_sum,Finsupp.finsetSum_apply,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [shift,show (O).degree = 0 by ext i; simp [Weight.degree,Weight.vacuum],add_zero]
  exact hit_eq _ _ _ l (h.regular j)

theorem expansion (l : 2 ≤ k) (av : a ≠ v) (ao : a ≠ O) (vo : v ≠ O) :
    series k d = (C₀).repr (series k d) O • (C₀) O + (C₀) a - (C₀) v := by
  apply (C₀).repr.injective
  ext c
  simp only [map_add,map_sub,map_smul,Basis.repr_self,Finsupp.add_apply,Finsupp.sub_apply,
    Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
  by_cases p : c = O
  · simp [p,ao,vo]
  rw [ite_eq_right (Ne.symm p),mul_zero,zero_add,h.vacuum l]
  by_cases r : a = c
  · subst c
    rw [h.adjoint]
    simp [Ne.symm av]
  by_cases q : v = c
  · subst c
    rw [h.vector]
    simp [av]
  have n (j) : reflect t (d j) (u j) ≠ c.degree := by
    intro e
    rcases h.support j (by rw [e]; exact fun i => Int.natCast_nonneg _) with g|g|g
    · exact p (Weight.degree_injective (e.symm.trans (g.trans
        (by ext i; simp [Weight.degree,Weight.vacuum]))))
    · exact r (Weight.degree_injective (g.symm.trans e))
    exact q (Weight.degree_injective (g.symm.trans e))
  simp [hit,n,r,q]

theorem square (l : 2 ≤ k) (av : a ≠ v) (ao : a ≠ O) (vo : v ≠ O)
    (p : a.val = t.adjointLabel) (ne : z ≠ a) (diff : a.degree + a.degree ≠ z.degree) :
    t.verlinde k a a z = t.verlinde k v a z + m := by
  have e : (C₀).repr (series k d * (C₀) a) z = (m:ℂ) := by
    rw [translate_of_perm (permute d (fun _ _ => h.inj _ _) h.stable),
      map_sum,Finsupp.finsetSum_apply,← h.target,Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [shift]
    split
    · rename_i r
      rw [r,top _ _ p ne diff,Int.cast_zero]
    · rename_i r
      exact hit_eq _ _ _ l ((h.second j).resolve_left r)
  rw [h.expansion l av ao vo,sub_mul,add_mul,smul_mul_assoc] at e
  simp only [map_sub,map_add,map_smul,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
    smul_eq_mul] at e
  rw [← verlinde,verlinde_vacuum,ite_eq_right (Ne.symm ne),mul_zero,zero_add] at e
  exact (sub_eq_iff_eq_add'.mp e)

end Test
end OrbitRow
end CatLib.WZW
