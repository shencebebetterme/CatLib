/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:06:22 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedBounds

/-! # The adjoint branching table for A₃ at level four

Unshifted Dynkin labels and the branching coefficients of [CS, (7)].
The invertible labels are ordered by powers of 400 as in [Gannon, §2.2].
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace AdjointRows
open FusionCenter
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Triple := Fin 5 × Fin 5 × Fin 5
abbrev Weight := {a : Triple // a.1.val + a.2.1.val + a.2.2.val ≤ 4}

def table : Fin 3 → List Triple
  | 0 => [(0,0,0),(2,1,0),(0,1,2),(0,4,0)]
  | 1 => [(1,0,1),(4,0,0),(1,2,1),(0,0,4)]
  | 2 => [(1,1,1),(1,1,1)]

def mult (i : Fin 3) (a : Weight) : ℕ := (table i).count a.val

def current : Fin 4 → Weight
  | 0 => ⟨(0,0,0),by decide⟩
  | 1 => ⟨(4,0,0),by decide⟩
  | 2 => ⟨(0,4,0),by decide⟩
  | 3 => ⟨(0,0,4),by decide⟩

theorem size : Fintype.card Weight = 35 := by decide +kernel

theorem gram : ∀ i j, ∑ a : Weight, mult j a * mult i a =
    if i = j then 4 else 0 := by decide +kernel

theorem fermion : ∀ i, 0 < mult 1 (current i) ↔ i = 1 ∨ i = 3 := by decide +kernel

def charge (a : Triple) : ℕ := a.1.val + 2 * a.2.1.val + 3 * a.2.2.val

/-- Independent check of the surviving rows by the monodromy charges. -/
theorem surviving : ∀ k : Fin 4, (∀ i : Fin 3, ∀ a : Weight, 0 < mult i a →
    (k.val * charge a.val) % 4 = if i = 2 then 2 else 0) ↔ k = 1 ∨ k = 3 := by
  decide +kernel

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R]
  {e : Fin 3 ≃ SimpleClass (LocalModules R)}

/-- Categorical inputs from the conformal embedding and simple-current
classification. Reversing the braiding leaves these data unchanged. -/
structure Embedding (e : Fin 3 ≃ SimpleClass (LocalModules R)) where
  lab : Weight ≃ SimpleClass M.C
  coeff : ∀ i a, Module.finrank ℂ ((lab a).rep ⟶ branch e i) = mult i a
  group : Fin 4 ≃ (Skeleton M.C)ˣ
  add : ∀ i j, group (i+j) = group i * group j
  labels : ∀ i, row ℂ (group i) = lab (current i)

namespace Embedding
variable (V : Embedding e)

include V in
theorem matrix (i j : Fin 3) :
    Module.finrank ℂ (branch e i ⟶ branch e j) = if i = j then 4 else 0 := by
  let := Fintype.ofEquiv Weight V.lab
  refine (hom_finrank_image ℂ (𝟭 M.C) (branch e i) (branch e j)).trans ?_
  rw [← Equiv.sum_comp V.lab, ← gram]
  apply Finset.sum_congr rfl
  intro a _
  change Module.finrank ℂ ((V.lab a).rep ⟶ branch e j) *
    Module.finrank ℂ (branch e i ⟶ (V.lab a).rep) = _
  rw [← simple_hom_finrank_swap ℂ (V.lab a).rep, V.coeff, V.coeff]

theorem occurs (k : Fin 4) : Occurs (V.group k) (branch e 1) ↔ k = 1 ∨ k = 3 := by
  rw [occurs_iff_pos,V.labels,V.coeff,fermion]

def odds : {k : Fin 4 // k = 1 ∨ k = 3} ≃ Fin 2 where
  toFun k := if k.val = 1 then 0 else 1
  invFun i := if i = 0 then ⟨1,by simp⟩ else ⟨3,by simp⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def counting : {g : (Skeleton M.C)ˣ // Occurs g (branch e 1)} ≃ Fin 2 :=
  (Equiv.subtypeEquiv V.group fun k => (V.occurs k).symm).symm.trans odds

include V in
theorem squareOrder (g : {g : (Skeleton M.C)ˣ // Occurs g (branch e 1)}) :
    orderOf (g.val ^ 2) = 2 := by
  have one : V.group 0 = 1 := by
    apply mul_left_cancel (a := V.group 0)
    rw [← V.add,add_zero,mul_one]
  have two : orderOf (V.group 2) = 2 := by
    have dvd : orderOf (V.group 2) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [sq,← V.add,show (2:Fin 4) + 2 = 0 by decide,one])
    rcases (Nat.dvd_prime Nat.prime_two).mp dvd with eq | eq
    · exact (by decide : (2 : Fin 4) ≠ 0) (V.group.injective
        ((orderOf_eq_one_iff.mp eq).trans one.symm)) |>.elim
    exact eq
  obtain ⟨g,hg⟩ := g
  obtain ⟨k,rfl⟩ := V.group.surjective g
  change orderOf (V.group k ^ 2) = 2
  rw [sq, ← V.add]
  rcases (V.occurs k).mp hg with rfl | rfl <;> exact two

end Embedding
end AdjointRows
end CatLib.PivotalHeight
