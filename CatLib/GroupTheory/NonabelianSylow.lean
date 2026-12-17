/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:13 +08:00
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # A nonabelian normal p-subgroup inside a nilpotent normal subgroup

The Sylow factors of a finite nilpotent group are characteristic.
If they were all abelian, their direct product would be abelian.
-/

public section
namespace CatLib
open Subgroup
open scoped IsMulCommutative

/-- A nonabelian nilpotent normal subgroup contains a nonabelian
p-subgroup normal in the whole ambient group. -/
theorem exists_nonabelian_normal_pgroup_le (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (nonab : ¬ IsMulCommutative N) :
    ∃ (P : Subgroup G) (q : ℕ), P ≤ N ∧ P.Normal ∧ q.Prime ∧ IsPGroup q P ∧
      ¬ IsMulCommutative P := by
  by_contra h
  have ab (p : (Nat.card N).primeFactors) (Q : Sylow p N) : IsMulCommutative Q.1 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have : Fact (Nat.Prime p.val) := ⟨hp⟩
    have : Q.1.Characteristic := Q.characteristic_of_normal inferInstance
    have hm : IsMulCommutative (Q.1.map N.subtype) := by
      by_contra hn
      exact h ⟨_,p.val,map_subtype_le Q.1,inferInstance,hp,Q.2.map N.subtype,hn⟩
    exact .of_setLike_mul_comm fun x hx y hy => N.subtype_injective (setLike_mul_comm
      (show N.subtype x ∈ Q.1.map N.subtype from ⟨x,hx,rfl⟩)
      (show N.subtype y ∈ Q.1.map N.subtype from ⟨y,hy,rfl⟩))
  let e := Sylow.directProductOfNormal (G := N) (fun {_ _} _ => inferInstance)
  apply nonab
  rw [isMulCommutative_iff]
  intro x y
  apply e.symm.injective
  rw [map_mul,map_mul]
  funext p Q
  have := ab p Q
  exact mul_comm (e.symm x p Q) (e.symm y p Q)

theorem exists_nonabelian_normal_pgroup (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (nonab : ¬ IsMulCommutative N) :
    ∃ (P : Subgroup G) (q : ℕ), P.Normal ∧ q.Prime ∧ IsPGroup q P ∧
      ¬ IsMulCommutative P := by
  obtain ⟨P,q,_,h⟩ := exists_nonabelian_normal_pgroup_le G N nonab
  exact ⟨P,q,h⟩

end CatLib
