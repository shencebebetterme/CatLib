/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:51:53 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DeligneConsequences

/-! # The intrinsic sign grading over an arbitrary characteristic-zero field -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C] [Fintype (SimpleClass C)]

/-- A nonzero odd object has strictly negative integral dimension. -/
theorem Parity.dimension_odd (p : Parity C)
    (hp : letI := p.koszul k; IsPositiveSymmetricOver k C)
    {X : C} (h : (p.grading k).component k C (-1) X) (nz : ¬ IsZero X) :
    ∃ n : ℕ, 0 < n ∧ symmetricDimension k X = -(n : k) := by
  obtain ⟨n,hn,e,_⟩ := (letI := p.koszul k; IsPositiveSymmetricOver.exists_dim_pos hp X nz)
  refine ⟨n, hn, ?_⟩
  have eq := (p.dimension_koszul k X).symm.trans e
  rw [p.app_of_component k h, map_smul, smul_eq_mul, ribbonTrace_id_eq_symmetricDimension] at eq
  simpa [neg_eq_iff_eq_neg] using eq

/-- EGNO's sign conditions on *all* objects of the two components. -/
def FusionGrading.HasDimensionSignsOver (γ : FusionGrading k C ℤˣ) : Prop :=
  (∀ X : C, γ.component k C 1 X → ∃ n : ℕ, symmetricDimension k X = n) ∧
  (∀ X : C, γ.component k C (-1) X → ¬ IsZero X →
    ∃ n : ℕ, 0 < n ∧ symmetricDimension k X = -(n : k))

private theorem signs_unique_over (γ δ : FusionGrading k C ℤˣ)
    (h : γ.HasDimensionSignsOver k) (h' : δ.HasDimensionSignsOver k) : γ = δ := by
  have clash (a b : FusionGrading k C ℤˣ) (ha : a.HasDimensionSignsOver k)
      (hb : b.HasDimensionSignsOver k) (i : SimpleClass C)
      (ea : a.degree i = 1) (eb : b.degree i = -1) : False := by
    obtain ⟨m, hm⟩ := ha.1 _ ((a.component_simple_rep _ i).mpr ea)
    obtain ⟨n, hn, hneg⟩ := hb.2 _ ((b.component_simple_rep _ i).mpr eb) (Simple.not_isZero _)
    have eq : (m : k) + n = 0 := by rw [← hm, hneg, neg_add_cancel]
    rw [← Nat.cast_add, Nat.cast_eq_zero] at eq
    omega
  have same : γ.degree = δ.degree := by
    funext i
    rcases Int.units_eq_one_or (γ.degree i) with e | e <;>
      rcases Int.units_eq_one_or (δ.degree i) with e' | e'
    · exact e.trans e'.symm
    · exact (clash γ δ h h' i e e').elim
    · exact (clash δ γ h' h i e' e).elim
    · exact e.trans e'.symm
  rcases γ with ⟨a, ha⟩
  rcases δ with ⟨b, hb⟩
  change a = b at same
  subst b
  rfl

/-- EGNO 9.9.14. The signs of dimensions determine the grading, also when
there are no nonzero odd objects. -/
theorem existsUnique_signGrading_over (C : Type*) [Category* C] [FusionCategory k C]
    [SymmetricCategory C] [Fintype (SimpleClass C)] :
    ∃! γ : FusionGrading k C ℤˣ, γ.HasDimensionSignsOver k := by
  obtain ⟨p, hp⟩ := exists_positive_symmetry_over k C
  have signs : (p.grading k).HasDimensionSignsOver k :=
    ⟨fun _ h => p.dimension_neutral k hp h, fun _ h => p.dimension_odd k hp h⟩
  exact ⟨_, signs, fun γ hγ => signs_unique_over k _ _ hγ signs⟩

end CatLib
