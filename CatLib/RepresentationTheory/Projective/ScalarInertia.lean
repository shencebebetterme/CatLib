/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:04:53 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.MinimalCounterexample
public import CatLib.RepresentationTheory.Projective.ScalarCosets
public import CatLib.RepresentationTheory.Projective.ScalarCharacter
public import CatLib.RepresentationTheory.Projective.CharacterShift
public import CatLib.RepresentationTheory.Projective.ConjugationSection

/-! # Inertia of a minimal abelian normal subgroup

In a smallest counterexample to EGNO 7.12.23 the index of inertia is
strictly greater than one. The minimal pairing dichotomy makes the
constituent a projective character. The kernel of the resulting coset
action is precisely the centralizer, as in Liebler–Yellen §2.
-/

public section
namespace CatLib.IsCentralType.MinimalCounterexample

open Subgroup ProjectiveRep ProjectiveRep.Clifford Module

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
attribute [local instance] ProjectiveRep.Clifford.commutantRing

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (m : MinimalCounterexample k G)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)

include m ne minimal

/-- The Clifford subgroup is solvable, has the full index, and contains
the stabilizer of the scalar character. Its core equals the centralizer. -/
theorem scalar_inertia :
    ∃ (ψ : G → G → kˣ) (X : ProjectiveRep ψ) (_ : Nontrivial X.V)
      (χ : A → kˣ) (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b)) (J : Subgroup G),
      Group.IsSolvable J ∧ J.index = Nat.card A ∧ J.normalCore = centralizer (A : Set G) ∧
      (∀ z : G, z ∈ centralizer (A : Set G) → ∀ a : A, ψ z a = ψ a z) ∧
      (∀ g, X.characterTranslation mul g = 1 → g ∈ J) := by
  obtain ⟨ψ, hc, hs⟩ := m.central
  obtain ⟨X, _⟩ := exists_regular hc
  obtain ⟨M, _, _, _, _, ρ, unit, mul, irr⟩ := exists_irreducible hc A
  let := Fintype.ofFinite (G ⧸ A)
  let W := coinduced ψ ρ
  have pos : 0 < finrank k M := finrank_pos
  let : Nontrivial W := Module.nontrivial_of_finrank_pos (R := k) (by
    rw [show finrank k W = A.index * finrank k M from finrank_coinduced ρ hc unit mul]
    exact mul_pos (Nat.pos_of_ne_zero index_ne_zero_of_finite) pos)
  let D := divisionGrading (hc := hc) irr
  let π := QuotientGroup.mk' A
  let J := D.support.comap π
  have := (coinduced_rank hc ρ hs).1
  have solv := m.solvable_inertia_quotient A ne D.support D.centralType
  have ker : Group.IsSolvable π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  have sj : Group.IsSolvable J := solvable_comap π D.support
  have proper : J ≠ ⊤ := by
    intro e
    rw [e] at sj
    exact m.nonsolvable (Group.isSolvable_of_surjective
      (f := (Subgroup.topEquiv : _ ≃* G).toMonoidHom) Subgroup.topEquiv.surjective)
  have order : Nat.card A = J.index * finrank k M ^ 2 := by
    rw [D.support.index_comap_of_surjective (QuotientGroup.mk'_surjective A)]
    exact support_formula ρ hs unit mul irr
  have lt : finrank k M ^ 2 < Nat.card A := by
    rw [order]
    exact lt_mul_of_one_lt_left (pow_pos pos _) (one_lt_index_of_ne_top proper)
  have scalar := minimal_scalar X A minimal ρ unit mul irr lt
  have size : J.index = Nat.card A := by rw [order, scalar_finrank scalar irr, one_pow, mul_one]
  have supp : ∀ z ∈ J, ∃ T : commutant (coinducedShift ρ hc), grade (π z) T ∧ T ≠ 0 :=
    fun _ hz => hz
  have inside (z : G) (hz : z ∈ centralizer (A : Set G)) (symm : ∀ a : A, ψ z a = ψ a z) :
      z ∈ J := by
    change π z ∈ D.support
    apply inv_mem_iff.mp
    exact ⟨centralShift (ρ := ρ) hc hz symm, centralShift_grade hc hz symm,
      centralShift_ne_zero hc hz symm⟩
  have cs := solvable_centralizer_of_inertia A D.support
    (fun z hz => inside z z.property (commutes_derived hc hz))
  have cent := X.symmetric_centralizer A minimal J m.nonsolvable size.le cs
    (symmetric_on_inertia scalar supp)
  have le : centralizer (A : Set G) ≤ J := fun z hz => inside z hz (cent z hz)
  obtain ⟨χ, prod, act⟩ := scalar_character scalar unit mul
  refine ⟨ψ, X, inferInstance, χ, prod, J, sj, size, ?_, cent, ?_⟩
  · exact le_antisymm (core_le_centralizer scalar supp hs) (normal_le_normalCore.mpr le)
  · exact fun g e => characterShift_mem X hc prod act g e

end CatLib.IsCentralType.MinimalCounterexample
