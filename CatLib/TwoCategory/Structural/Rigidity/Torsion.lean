/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:19 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Lift
public import CatLib.GroupTheory.FiniteAssociators

/-! # Torsion pentagonators on the pointed scalar skeleton

Multiplying the five-object coherence diagram over the last degree
produces a prescribed primitive of the group-order power. Taking
pointwise roots of that primitive, preserving the unit, gives a
monoidal biequivalence to a model with root-of-unity pentagonator.
No characteristic assumption is needed for finiteness.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {G A : Type*} [Group G] [CommGroup A] {π : G → G → G → G → A}

/-- The product of `π` over its last entry. -/
def fourNorm [Fintype G] (π : G → G → G → G → A) (a b c : G) : A :=
  ∏ t, π a b c t

/-- The four-cocycle law implies `π ^ |G| = δ(fourNorm π)`. -/
theorem IsFourCocycle.pow_card [Fintype G] (h : IsFourCocycle π) (a b c d : G) :
    π a b c d ^ Fintype.card G = fourCoboundary (fourNorm π) a b c d := by
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun t _ => h a b c d t)
  have reindex : ∏ t, π a b c (d*t) = ∏ t, π a b c t :=
    Equiv.prod_comp (Equiv.mulLeft d) (π a b c)
  simp only [Finset.prod_mul_distrib, reindex, Finset.prod_const, Finset.card_univ] at e
  exact (eq_div_iff_mul_eq'').mpr e.symm

/-- A choice of roots for a positive power that takes the unit to the unit. -/
theorem exists_unital_roots (A : Type*) [CommGroup A] [RootableBy A ℕ] (m : ℕ) (hm : m ≠ 0) :
    ∃ r : A → A, r 1 = 1 ∧ ∀ a, r a ^ m = a := by
  choose s h using RootableBy.surjective_pow A ℕ hm
  refine ⟨fun a => if a = 1 then 1 else s a, by simp, fun a => ?_⟩
  by_cases e : a = 1
  · simp [e]
  · simpa [e] using h a

namespace TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon

/-- The product over the final degree retains the three remaining unit constraints. -/
theorem normalized_norm [Fintype G] (n : Normalized π) :
    IsNormalizedAssociator (fourNorm π) := by
  constructor <;> intros <;> simp [fourNorm,n.one_left,n.one_second,n.one_third]

/-- The boundary of a normalized comparison cochain is normalized. -/
theorem normalized_boundary {j : G → G → G → A} (n : IsNormalizedAssociator j) :
    Normalized (fourCoboundary j) := by
  constructor <;> intros <;> simp [fourCoboundary,n.left,n.middle,n.right]

/-- Multiplying by the inverse boundary of a unital comparison preserves
all four unit constraints of the pentagonator. -/
theorem normalized_shift (n : Normalized π) {j : G → G → G → A} (m : IsNormalizedAssociator j) :
    Normalized (shift π j) := by
  have e := normalized_boundary m
  constructor <;> intros <;> simp [shift,n.one_left,n.one_second,n.one_third,n.one_right,
    e.one_left,e.one_second,e.one_third,e.one_right]

/-- Taking a unital root of the norm reduces the four-cocycle to torsion
via a strictly unital three-cochain. -/
theorem exists_torsion_gauge [Fintype G] [RootableBy A ℕ] (h : IsFourCocycle π)
    (n : Normalized π) : ∃ j, IsNormalizedAssociator j ∧
      ∀ a b c d, shift π j a b c d ^ Fintype.card G = 1 := by
  obtain ⟨r,hr,hp⟩ := exists_unital_roots A (Fintype.card G) Fintype.card_pos.ne'
  let j (a b c : G) := r (fourNorm π a b c)
  have m := normalized_norm n
  refine ⟨j,?_,?_⟩
  · constructor <;> intros <;> simp [j,m.left,m.middle,m.right,hr]
  · intro a b c d
    rw [shift,div_pow,h.pow_card]
    simp only [fourCoboundary,j,div_pow,mul_pow,hp,div_self']

/-- Starting from an arbitrary four-cocycle, find a normalized,
group-order-torsion representative in its cohomology class. -/
theorem exists_root_representative [Fintype G] [RootableBy A ℕ] (h : IsFourCocycle π) :
    ∃ ρ, IsFourCocycle ρ ∧ Normalized ρ ∧
      (∀ a b c d, ρ a b c d ^ Fintype.card G = 1) ∧
      ∃ j, ∀ a b c d, π a b c d = ρ a b c d * fourCoboundary j a b c d := by
  obtain ⟨ρ,hρ,nρ,v,hv⟩ := normalize_four h
  obtain ⟨j,m,p⟩ := exists_torsion_gauge hρ nρ
  refine ⟨shift ρ j,cocycle_shift hρ j,normalized_shift nρ m,p,
    fun a b c => j a b c * v a b c,?_⟩
  intro a b c d
  rw [fourCoboundary_mul, ← mul_assoc, shift, div_mul_cancel, hv]

variable (G : Type*) (k : Type*) [Group G] [Fintype G] [Field k]

/-- A table of roots of unity with the order of the grading group. -/
abbrev Table := G → G → G → G → rootsOfUnity (Fintype.card G) k

/-- The underlying four-cochain of a table. -/
def values (t : Table G k) (a b c d : G) : kˣ := t a b c d

/-- Only tables satisfying five-object coherence and all four unit laws are retained. -/
abbrev Data := {t : Table G k // IsFourCocycle (values G k t) ∧ Normalized (values G k t)}

theorem finite_data : Finite (Data G k) := by
  let : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  unfold Data Table
  infer_instance

variable {G k}

/-- Realize an admissible table as a coherent categorical pentagonator. -/
def realize (t : Data G k) : Model G kˣ := Model.twist t.2.1 t.2.2

/-- Every scalar skeleton admits a degree-preserving monoidal biequivalence
to one of the root-of-unity models. -/
theorem exists_table [IsAlgClosed k] (M : Model G kˣ) :
    ∃ t : Data G k, Nonempty (Gauge M (realize t) (MonoidHom.id G)) := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨j,m,p⟩ := exists_torsion_gauge M.cocycle M.normalized
  let t : Table G k := fun a b c d => ⟨shift M.scalar j a b c d, p a b c d⟩
  let u : Data G k := ⟨t,cocycle_shift M.cocycle j,normalized_shift M.normalized m⟩
  exact ⟨u,⟨Gauge.ofCochain m (fun _ _ _ _ => (div_mul_cancel _ _).symm)⟩⟩

end TwoCategory.Structural.Rigidity

open TwoCategory.Structural.Rigidity TwoCategory.Pointed.Pentagon

universe u

/-- Ordinary fourth cohomology is finite for a finite grading group
and algebraically closed coefficients, even in positive characteristic. -/
theorem finite_four_cohomology (G k : Type u) [Group G] [Finite G] [Field k] [IsAlgClosed k] :
    Finite (groupCohomology (trivialAssociatorCoefficients G kˣ) 4) := by
  let := Fintype.ofFinite G
  let := finite_data G k
  apply Finite.of_surjective (fun t : Data G k => (realize t).cocycle.cohomologyClass)
  intro ξ
  obtain ⟨_,h,n,rfl⟩ := normalized_representative ξ
  obtain ⟨t,g⟩ := exists_table (Model.twist h n)
  exact ⟨t,((fixed_iff _ _).mp g).symm⟩

end CatLib
