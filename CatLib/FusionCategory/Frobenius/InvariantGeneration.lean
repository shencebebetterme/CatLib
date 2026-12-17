/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:54:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantRecursion
public import Mathlib.RingTheory.FiniteType

/-! # Finite generation from a vanishing degree of the invariant quotient

The final induction in Proposition 2.3 applies both to the invariant
algebra and to the multiplicity modules. A finite union of bases of
homogeneous pieces supplies explicit generators in bounded degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (X : C) {U : C} {t d : ℕ}

/-- The degree-zero action on all columns is the given field action. -/
theorem algebraMap_smul_of (c : k) (f : columns X U d) :
    algebraMap k (InvariantAlgebra X) c • DirectSum.of (columns X U) d f =
      DirectSum.of (columns X U) d (c • f) := by
  change DirectSum.of (invariants X) 0 (c • π X 0) • DirectSum.of (columns X U) d f = _
  rw [← of_actTo k X _ (Nat.zero_add d), actTo, ← Category.assoc, comp_act, Category.comp_id,
    smul_act, Linear.smul_comp, act_unit]

/-- The finite list of bases of components strictly below degree `t`. -/
def generatorsBelow (U : C) (t : ℕ) : Set (ColumnModule X U) :=
  Set.range fun i : Σ d : Fin t, Fin (finrank k (columns X U d.val)) =>
    DirectSum.of (columns X U) i.1.val (finBasis k _ i.2)

theorem finite_generatorsBelow (U : C) (t : ℕ) : (generatorsBelow k X U t).Finite :=
  Set.finite_range _

private theorem low_degree (P : ColumnModule X U → Prop) (hd : d < t)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (scale : ∀ (c : k) (f : columns X U d), P (DirectSum.of (columns X U) d f) →
      P (DirectSum.of (columns X U) d (c • f)))
    (gen : ∀ x ∈ generatorsBelow k X U t, P x) (f : columns X U d) :
    P (DirectSum.of (columns X U) d f) := by
  let b := finBasis k (columns X U d)
  rw [← b.sum_repr f, map_sum]
  apply Finset.sum_induction
  · exact add
  · exact zero
  · intro i _
    exact scale _ _ (gen _ ⟨⟨⟨d, hd⟩, i⟩, rfl⟩)

/-- The shared induction principle for modules and the algebra itself. -/
theorem induction_of_quotient (h : IsZero (positiveQuotient k X t))
    (P : ColumnModule X U → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (low : ∀ d < t, ∀ f, P (DirectSum.of (columns X U) d f))
    (step : ∀ i : PositiveSlot k X t, ∀ (m : ColumnModule X U), P m →
      P (DirectSum.of (invariants X) _ (positiveBasis k X i) • m)) :
    ∀ m, P m := by
  intro m
  induction m using DirectSum.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | of d f =>
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d < t
      · exact low d hd f
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
      obtain ⟨g, hg⟩ := positive_recursion_module k X h n f
      rw [hg]
      apply Finset.sum_induction
      · exact add
      · exact zero
      · intro i _
        exact step i _ (ih _ (by omega) (g i))

/-- Every multiplicity module is generated over `R` by degrees below `t`. -/
theorem span_generatorsBelow (h : IsZero (positiveQuotient k X t)) (U : C) :
    Submodule.span (InvariantAlgebra X) (generatorsBelow k X U t) = ⊤ := by
  let N := Submodule.span (InvariantAlgebra X) (generatorsBelow k X U t)
  apply top_unique
  intro m _
  refine induction_of_quotient k X h (· ∈ N) N.zero_mem
    (fun _ _ => N.add_mem) ?_ (fun _ _ hm => N.smul_mem _ hm) m
  intro d hd f
  refine low_degree k X (· ∈ N) hd N.zero_mem (fun _ _ => N.add_mem) ?_
    (fun _ hx => Submodule.subset_span hx) f
  intro c g hg
  rw [← algebraMap_smul_of]
  exact N.smul_mem _ hg

theorem finite_columns (h : IsZero (positiveQuotient k X t)) (U : C) :
    Module.Finite (InvariantAlgebra X) (ColumnModule X U) :=
  Module.Finite.of_fg_top <| Submodule.fg_def.mpr
    ⟨_, finite_generatorsBelow k X U t, span_generatorsBelow k X h U⟩

/-- Invariant components up to degree `t` generate the invariant algebra. -/
theorem adjoin_generatorsBelow (h : IsZero (positiveQuotient k X t)) :
    Algebra.adjoin k (generatorsBelow k X (𝟙_ C) (t+1)) = ⊤ := by
  let R := Algebra.adjoin k (generatorsBelow k X (𝟙_ C) (t+1))
  have low (d : ℕ) (hd : d < t+1) (f : invariants X d) :
      DirectSum.of (invariants X) d f ∈ R := by
    refine low_degree k X (U := 𝟙_ C) (· ∈ R) hd R.zero_mem (fun _ _ => R.add_mem) ?_
      (fun _ hx => Algebra.subset_adjoin hx) f
    intro c g hg
    rw [DirectSum.of_smul k]
    exact R.smul_mem hg c
  apply top_unique
  intro m _
  refine induction_of_quotient k X h (U := 𝟙_ C) (· ∈ R) R.zero_mem
    (fun _ _ => R.add_mem) (fun d hd => low d (by omega)) ?_ m
  intro i z hz
  exact R.mul_mem (low _ (by omega) (positiveBasis k X i)) hz

theorem finiteType_invariants (h : IsZero (positiveQuotient k X t)) :
    Algebra.FiniteType k (InvariantAlgebra X) :=
  ⟨Subalgebra.fg_def.mpr ⟨_, finite_generatorsBelow k X (𝟙_ C) (t+1),
    adjoin_generatorsBelow k X h⟩⟩

end CatLib.Frobenius.BraidCoinvariants
