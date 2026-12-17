/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:59 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Examples
public import CatLib.TwoCategory.Pointed.Rep.Morita
public import CatLib.TwoCategory.Local.Ordered.Interfaces

/-! # From invertible coset walls to linear Morita equivalences

The ordered powerset model detects conjugacy of subgroups. Fixing an
admissible cochain at the source, conjugacy is exactly the condition
that some target cochain gives an equivalence of the induced linear
module categories. The corresponding reduced condensates are isomorphic.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Walls
open CategoryTheory Gray.Ordered.Alg
open scoped Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
    (H K : Subgroup G) (p : H → H → kˣ) (hp : IsSubgroupAlgebraCochain ω H p)

/-- The support test, with the target cochain existentially quantified. -/
theorem lifts [Finite G] :
    Nonempty (Bicategory.Equivalence (subgroup H) (subgroup K)) ↔
    ∃ (q : K → K → kˣ) (hq : IsSubgroupAlgebraCochain ω K q),
      Nonempty (Bicategory.Equivalence (Rep.induce h H p hp) (Rep.induce h K q hq)) := by
  rw [morita_iff_conjugate]
  simp_rw [Rep.equivalent_iff_morita, ← Rep.conjugate_morita_iff h H p hp K]
  exact exists_congr fun _ => eq_comm

/-- Lift a wall and identify the full centers in the braided category
of twisted-double modules, using the same choice of target cochain. -/
theorem transport [Fintype G] (n : IsNormalizedAssociator ω)
    (e : Bicategory.Equivalence (subgroup H) (subgroup K)) :
    ∃ (q : K → K → kˣ) (hq : IsSubgroupAlgebraCochain ω K q),
      Nonempty (Bicategory.Equivalence (Rep.induce h H p hp) (Rep.induce h K q hq)) ∧
      Nonempty (TwistedDouble.subgroupLagrangian h n H p hp ≅
        TwistedDouble.subgroupLagrangian h n K q hq) := by
  obtain ⟨q, hq, eq⟩ := (lifts h H K p hp).mp ⟨e⟩
  exact ⟨q, hq, eq, TwistedDouble.subgroupLagrangian_iso_of_morita h n H p hp K q hq
    ((Rep.equivalent_iff_morita h H p hp K q hq).mp eq)⟩

open CatLib.TwoCategory.Pointed.Symmetric

/-- Conjugating by the three-cycle moves the transposition subgroup. -/
def moved : Subgroup S₃ := (Stab t).map (MulAut.conj c).toMonoidHom

theorem distinct : Stab t ≠ moved := by
  intro e
  have ht : c*t*c⁻¹ ∈ moved := ⟨t, (centralizer_t t).mpr (Or.inr rfl), rfl⟩
  rw [← e, centralizer_t] at ht
  exact (by decide : ¬(c*t*c⁻¹ = 1 ∨ c*t*c⁻¹ = t)) ht

/-- An explicit invertible coset interface with different endpoints. -/
def permutationWall : Bicategory.Equivalence (subgroup (Stab t)) (subgroup moved) :=
  wallEquivalence (g := c) (wall_iff_conjugate.mpr rfl)

/-- In the vacuum theory this interface lifts to a linear equivalence
together with an isomorphism of Lagrangian algebras. -/
theorem permutation_transport :
    let f := fun _ _ _ : S₃ => (1 : ℂˣ)
    let a : IsAssociatorCocycle f := by intro x y z w; simp [f]
    let n : IsNormalizedAssociator f := ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩
    let p := fun _ _ : Stab t => (1 : ℂˣ)
    let b : IsSubgroupAlgebraCochain f (Stab t) p := by intro x y z; simp [p, f]
    ∃ (q : moved → moved → ℂˣ) (hq : IsSubgroupAlgebraCochain f moved q),
      Nonempty (Bicategory.Equivalence (Rep.induce a _ _ b) (Rep.induce a _ _ hq)) ∧
      Nonempty (TwistedDouble.subgroupLagrangian a n _ _ b ≅
        TwistedDouble.subgroupLagrangian a n _ _ hq) := by
  intro f a n p b
  exact transport a _ _ _ b n permutationWall

end CatLib.TwoCategory.Pointed.Walls
