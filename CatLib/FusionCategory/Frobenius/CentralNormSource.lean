/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:08:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPresentation
public import CatLib.FusionCategory.Frobenius.UltrametricBasis

/-! # Source norms for the central functor estimate

The reverse trace-dual bound is expressed by testing upper bounds for
the dual norm. This formulation does not assume that a supremum is attained.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {D : Type 1} [Category.{0} D] [FusionCategory k D]
    {q : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}

abbrev Sizes (D : Type 1) [Category.{0} D] := ∀ ⦃X Y : D⦄, (X ⟶ Y) → ℝ≥0

/-- The portion of the norm hypotheses of Lemma 5.1 needed to
transfer estimates. The constant is allowed to be arbitrary. -/
structure Source (q : PivotalStructure D) (w : AbsoluteValue k ℝ≥0)
    (r : Sizes D) : Prop where
  laws (X Y : D) : UltrametricNormLaws w (fun f : X ⟶ Y => r f)
  id (X : D) : r (𝟙 X) ≤ 1
  comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : r (f ≫ g) ≤ r f * r g
  tensor {X Y Z U : D} (f : X ⟶ Y) (g : Z ⟶ U) : r (f ⊗ₘ g) ≤ r f * r g
  defect : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {X Y : D} (f : X ⟶ Y) (a : ℝ≥0),
    (∀ g : Y ⟶ X, w (comparisonTrace k q.iso X (f ≫ g)) ≤ a * r g) → r f ≤ K * a

variable {r : Sizes D}

theorem Source.test (h : Source q w r) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {X Y : D} (f : X ⟶ Y), f ≠ 0 →
      ∃ g : Y ⟶ X, 0 < r g ∧ r f * r g ≤ K * w (comparisonTrace k q.iso X (f ≫ g)) := by
  obtain ⟨K, hK, hh⟩ := h.defect
  have hK' := lt_of_lt_of_le zero_lt_one hK
  have hp : 0 < 2 * K := mul_pos (by norm_num) hK'
  refine ⟨2 * K, hK.trans (by rw [two_mul]; exact le_add_self), ?_⟩
  intro X Y f hf
  by_contra! hne
  have hu : r f ≤ K * (r f / (2 * K)) := by
    apply hh
    intro g
    by_cases hg : g = 0
    · simp [hg]
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
    exact (hne g ((h.laws _ _).pos _ hg)).le
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm (r f)] at hu
  have := le_of_mul_le_mul_right hu ((h.laws _ _).pos _ hf)
  exact (lt_add_of_pos_left K hK').not_ge (by simpa only [two_mul] using this)

/-- The multiplicity bases follow from spherical completeness and the value group. -/
def Source.norm (h : Source q w r) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) : SourceNorm q w where
  r := r
  scalar := fun {X Y} => (h.laws X Y).scalar
  id_le := h.id
  comp_le := h.comp
  tensor_le := h.tensor
  K := h.test.choose
  one_le := h.test.choose_spec.1
  test := h.test.choose_spec.2
  orth X i := (h.laws i.rep X).exists_orthonormal hc (fun x => hr (r x))

end CatLib.Frobenius.CentralNorm
