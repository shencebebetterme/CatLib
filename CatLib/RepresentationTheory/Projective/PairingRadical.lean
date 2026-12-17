/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:06 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CommutatorCharacter

/-! # Pairing with a minimal normal subgroup

The scalar commutator defines a pairing of two normal subgroups which
centralize each other. Its radical is normal in the ambient group, so
on a minimal normal subgroup the pairing is trivial or separates points.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup

variable {k G : Type*} [Field k] [Group G] {ψ : G → G → kˣ}
    (X : ProjectiveRep ψ) [Nontrivial X.V]

include X

private theorem conjugate_multiplier (g x y : G) :
    ψ (g*x*g⁻¹) (g*y*g⁻¹) * ψ (g*(x*y)*g⁻¹) g * (ψ g x * ψ g y) =
      ψ (g*x*g⁻¹) g * ψ (g*y*g⁻¹) g * (ψ x y * ψ g (x*y)) := by
  let a := g*x*g⁻¹
  let b := g*y*g⁻¹
  have ha : a*g = g*x := inv_mul_cancel_right _ _
  have hb : b*g = g*y := inv_mul_cancel_right _ _
  have hab : g*(x*y)*g⁻¹ = a*b := by unfold a b; group
  calc
    _ = ψ b g * ψ a (g*y) * (ψ g x * ψ g y) := by
      change ψ a b * ψ (g*(x*y)*g⁻¹) g * _ = _
      rw [hab, X.multiplier_assoc a b g, hb]
    _ = ψ b g * ψ g x * (ψ g y * ψ a (g*y)) := by ac_rfl
    _ = ψ b g * ψ g x * (ψ a g * ψ (g*x) y) := by rw [← X.multiplier_assoc a g y, ha]
    _ = ψ a g * ψ b g * (ψ g x * ψ (g*x) y) := by ac_rfl
    _ = _ := by rw [X.multiplier_assoc g x y]

/-- Simultaneous conjugation preserves the symmetry of a multiplier at
a commuting pair. -/
theorem symmetric_conjugate (g : G) {x y : G} (c : Commute x y)
    (h : ψ x y = ψ y x) :
    ψ (g*x*g⁻¹) (g*y*g⁻¹) = ψ (g*y*g⁻¹) (g*x*g⁻¹) := by
  have e := X.conjugate_multiplier g x y
  rw [h, c.eq, mul_comm (ψ g x), mul_comm (ψ (g*x*g⁻¹) g)] at e
  exact mul_right_cancel (mul_right_cancel (e.trans (X.conjugate_multiplier g y x).symm))

/-- The right radical of the pairing with C is either all of A or
trivial. In the latter case the characters of C indexed by A are distinct. -/
theorem pairing_with_minimal (A C : Subgroup G) [A.Normal] [C.Normal]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (comm : A ≤ centralizer (C : Set G)) :
    (∀ z : C, ∀ a : A, ψ z a = ψ a z) ∨
      ∀ i j : A, i ≠ j → ∃ z : C, commutatorScalar ψ z i ≠ commutatorScalar ψ z j := by
  let χ (z : C) := X.commutatorCharacter A z
    (fun x => (mem_centralizer_iff.mp (comm x.2) _ z.2).symm)
  let R : Subgroup A := ⨅ z : C, (χ z).ker
  have mem (x : A) : x ∈ R ↔ ∀ z : C, ψ x z = ψ z x := by
    simp only [R, mem_iInf, MonoidHom.mem_ker, χ, commutatorCharacter,
      MonoidHom.coe_mk, OneHom.coe_mk, commutatorScalar, div_eq_one]
  let K := R.map A.subtype
  have norm : K.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    let a : A := ⟨g*x*g⁻¹, (inferInstance : A.Normal).conj_mem _ x.2 g⟩
    refine ⟨a, (mem a).mpr ?_, rfl⟩
    intro z
    let b : C := ⟨g⁻¹*z*g, by
      simpa using (inferInstance : C.Normal).conj_mem _ z.2 g⁻¹⟩
    have c : Commute (x : G) (b : G) := (mem_centralizer_iff.mp (comm x.2) _ b.2).symm
    have h := X.symmetric_conjugate g c ((mem x).mp hx b)
    have e : g*b*g⁻¹ = (z : G) := by change g*(g⁻¹*z*g)*g⁻¹ = _; group
    rw [e] at h
    exact h
  by_cases trivial : K = ⊥
  · right
    intro i j ne
    by_contra! h
    have eq (z : C) : χ z i = χ z j := by
      change commutatorScalar ψ i z = commutatorScalar ψ j z
      rw [commutatorScalar_swap ψ _ z, commutatorScalar_swap ψ (j : G) z, h z]
    have r : i * j⁻¹ ∈ R :=
      mem_iInf.mpr fun z => MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, eq, mul_inv_cancel])
    have zero : R = ⊥ := (map_eq_bot_iff_of_injective _ A.subtype_injective).mp trivial
    rw [zero, mem_bot] at r
    exact ne (mul_inv_eq_one.mp r)
  · left
    have eq : K = A := le_antisymm (map_subtype_le R) (minimal K norm trivial (map_subtype_le R))
    have full : R = ⊤ := by
      rwa [← map_subtype_inj (H := A), ← MonoidHom.range_eq_map, range_subtype]
    exact fun z a => ((mem a).mp (full.ge (mem_top a)) z).symm

/-- For a minimal abelian normal subgroup, its own alternating
commutator pairing is trivial or nondegenerate. -/
theorem minimal_pairing (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K) :
    (∀ a b : A, ψ a b = ψ b a) ∨
      (∀ i j : A, i ≠ j → ∃ a : A, commutatorScalar ψ a i ≠ commutatorScalar ψ a j) :=
  X.pairing_with_minimal A A minimal A.le_centralizer

end CatLib.ProjectiveRep
