/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:04:59 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingWeights
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Extracting a matching coefficient after insertion

The coefficient extractor is only used on the span of the matching
diagrams. An insertion maps these diagrams to linearly independent
multiples of diagrams, so coefficients can be read before insertion.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m n : List Bool}

local notation "w" => word t σ
local notation "M" => Matching (dualColor σ)

/-- The usual three values of the form parameter. -/
def Standard (σ : Option k) : Prop := σ = none ∨ σ = some 1 ∨ σ = some (-1)

/-- A linear extension of the coefficient functional from the matching span. -/
def coefficient (t : k) (σ : Option k) (a : Matching (dualColor σ) l) :
    (𝟙_ (Word t σ) ⟶ word t σ l) →ₗ[k] k :=
  (Finsupp.lapply a).comp (Finsupp.linearCombination k (Matching.value t σ)).leftInverse

theorem coefficient_value (t : k) (h : Standard σ) (a b : M l) [Decidable (a = b)] :
    coefficient t σ b (a.value t σ) = if a = b then 1 else 0 := by
  have z := LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_finsuppLinearCombination.mp (Matching.independent t σ l h))
  have e := LinearMap.leftInverse_apply_of_inj z (Finsupp.single a 1)
  rw [Finsupp.linearCombination_single, one_smul] at e
  rw [coefficient, LinearMap.comp_apply, e]
  exact Finsupp.single_apply

/-- An operation carrying the matching family into distinct matching lines. -/
def Separates (f : w l ⟶ w m) : Prop :=
  Straightens f ∧ LinearIndependent k (fun a : M l => a.value t σ ≫ f)

theorem Separates.post {f : w l ⟶ w m} {g : w m ⟶ w n}
    (h : Separates f) (e : Straightens g) (j : w n ⟶ w m) (hj : g ≫ j = 𝟙 _) :
    Separates (f ≫ g) := by
  refine ⟨h.1.comp e, ?_⟩
  apply LinearIndependent.of_comp (Linear.rightComp k (𝟙_ _) j)
  change LinearIndependent k (fun a : M l => (a.value t σ ≫ f ≫ g) ≫ j)
  simp only [Category.assoc, hj, Category.comp_id]
  exact h.2

theorem Separates.coefficient_comp (s : Standard σ) {f : w l ⟶ w m}
    (h : Separates f) (a : M l) (b : M m) (e : a.value t σ ≫ f = b.value t σ)
    {u : 𝟙_ (Word t σ) ⟶ w l} (hu : u ∈ cups t σ l) :
    coefficient t σ b (u ≫ f) = coefficient t σ a u := by
  classical
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c,rfl⟩ := hv
    by_cases eq : c = a
    · subst c
      simp [e, coefficient_value t s]
    obtain ⟨d,r,p⟩ := h.1 c
    have ne : d ≠ b := by
      rintro rfl
      apply eq
      exact (h.2.eq_of_smul_apply_eq_smul_apply r 1 a c (fun z => h.2.ne_zero c
        (by rw [p, z, zero_smul])) (by rw [one_smul, p, e])).symm
    simp [p, coefficient_value t s, ne, eq]
  | zero => simp
  | add u v _ _ i j => rw [Preadditive.add_comp, map_add, i, j, map_add]
  | smul c u _ i => rw [Linear.smul_comp, map_smul, i, map_smul]

/-- Apply a morphism on the suffix, leaving a specified prefix in place. -/
def onSuffix {X Y : List Bool} (f : w X ⟶ w Y) :
    ∀ l : List Bool, w (l ++ X) ⟶ w (l ++ Y)
  | [] => f
  | x :: l => strand t σ x ◁ onSuffix f l

theorem onSuffix_comp {X Y Z : List Bool} (f : w X ⟶ w Y) (g : w Y ⟶ w Z) (u : List Bool) :
    onSuffix (f ≫ g) u = onSuffix f u ≫ onSuffix g u := by
  induction u with
  | nil => rfl
  | cons x l ih => rw [onSuffix, onSuffix, onSuffix, ih, whiskerLeft_comp]

theorem onSuffix_id (X u : List Bool) :
    onSuffix (𝟙 (w X)) u = 𝟙 _ := by
  induction u with
  | nil => rfl
  | cons x l ih => erw [onSuffix, ih, whiskerLeft_id]; rfl

end CatLib.OrientedBrauer
