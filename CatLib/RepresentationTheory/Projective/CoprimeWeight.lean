/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:29:54 +08:00
-/
module

public import CatLib.GroupTheory.CentralChiefSection
public import CatLib.GroupTheory.CoprimeInertia
public import CatLib.RepresentationTheory.Projective.WeightInertia

/-! # Character data for the coprime normalizer problem

The ambient group E stays fixed throughout the descent. In G/A, the
nilpotent p′-subgroup K/A is normal and its product with the p-group
P/A is normal. The character on A need not be faithful or central.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

variable {K P : Subgroup E} {p : ℕ}

/-- Data retained by the scalar step in Howlett–Isaacs §3, with the
regularity test on the original group included. -/
structure CoprimeWeight (G A K P : Subgroup E) (χ : E → kˣ) (p : ℕ) : Prop where
  weight : InvariantWeight G A χ
  ramified : NoRegularCosets G A χ
  order : (Nat.card G : k) ≠ 0
  prime : p.Prime
  nil : Group.IsNilpotent K
  kg : K ≤ G
  pg : P ≤ G
  normal : G ≤ normalizer (K : Set E)
  product : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E)
  inter : K ⊓ P = A
  power : ∃ n : ℕ, A.relIndex P = p^n
  coprime : ¬ p ∣ A.relIndex K

namespace CoprimeWeight

variable (d : CoprimeWeight G A K P χ p)

theorem ak (d : CoprimeWeight G A K P χ p) : A ≤ K := d.inter.ge.trans inf_le_left
theorem ap (d : CoprimeWeight G A K P χ p) : A ≤ P := d.inter.ge.trans inf_le_right

variable [Finite E]
include d

theorem index : ¬ p ∣ P.relIndex (K ⊔ P) := by
  rw [CoprimeInertia.relIndex_product d.pg d.normal d.inter]
  exact d.coprime

/-- Descent to the inertia subgroup preserves all the group conditions
and the regularity criterion. -/
theorem descend (i : WeightInertia G A χ J B φ) (bk : B ≤ K) (pj : P ≤ J) :
    CoprimeWeight J B (K ⊓ J) (B ⊔ P) φ p := by
  obtain ⟨n, pp⟩ := d.power
  have bpj := sup_le i.upper.le pj
  obtain ⟨inter, nk, prod, pow, cop, _⟩ := CoprimeInertia.descend i.sub bk bpj i.le
    i.normal d.normal d.product d.inter pp d.coprime
  have order : (Nat.card J : k) ≠ 0 := by
    obtain ⟨m, eq⟩ := card_dvd_of_le i.le
    intro z
    apply d.order
    rw [eq, Nat.cast_mul, z, zero_mul]
  have nil := d.nil
  have small : Group.IsNilpotent (K ⊓ J : Subgroup E) :=
    isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique
      ((lowerCentralSeries_mono (Group.nilpotencyClass K) inf_le_left).trans
        (lowerCentralSeries_eq_bot_of_nilpotencyClass_le (S := K) le_rfl).le))
  exact ⟨i.upper, i.noRegularCosets d.ramified d.order, order, d.prime, small, inf_le_right,
    bpj, nk, prod, inter, ⟨n, pow⟩, cop⟩

end CoprimeWeight
end CatLib.ProjectiveRep
