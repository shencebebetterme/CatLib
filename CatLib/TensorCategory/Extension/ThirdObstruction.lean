/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:44:25 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Transport

/-! # The third obstruction for outer braided actions

The class `O₃(ρ) ∈ H³(G, Aut⊗(𝟭 C))` obstructs lifting a homomorphism of
isomorphism classes to associative monoidal comparison maps between actual
linear braided functors. Compare Etingof, Nikshych and Ostrik, *Fusion
categories and homotopy theory*, §8, on lifting homomorphisms to categorical
groups. Here the categorical group is that of braided tensor autoequivalences.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass
universe u v
variable {k : Type*} [CommSemiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] {G : Type (max u v)} [Group G]
  (ρ : G →* BraidedAutEquivClass k C)

/-- The canonical obstruction to lifting the outer action `ρ`. -/
def obstruction₃ : groupCohomology (twistedCoefficients (coefficients ρ)) 3 :=
  (representatives ρ).comparisons.defect_cocycle.cohomologyClass

variable {ρ}

/-- Changing both the chosen functors and the comparison maps preserves `O₃`. -/
theorem obstruction₃_eq {R : Representatives ρ} (m : R.Comparisons) :
    obstruction₃ ρ = m.defect_cocycle.cohomologyClass := by
  let u := (representatives ρ).change R
  let n := (representatives ρ).comparisons
  have h := n.related_ratio (u.pull m)
  apply (n.defect_cocycle.cohomologyClass_eq_iff m.defect_cocycle).mpr
  refine ⟨n.ratio (u.pull m), fun a b c => ?_⟩
  simpa only [u.pull_defect] using h.defect_change a b c

/-- For any fixed representatives `T g`, the third obstruction vanishes
exactly when one can choose associative monoidal isomorphisms
`T g ∘ T h ≅ T (g*h)`. -/
theorem obstruction₃_eq_zero_iff (R : Representatives ρ) :
    obstruction₃ ρ = 0 ↔ ∃ m : R.Comparisons, m.Associative := by
  constructor
  · intro h
    let m := R.comparisons
    rw [obstruction₃_eq m, m.defect_cocycle.cohomologyClass_eq_zero_iff] at h
    obtain ⟨j,hj⟩ := h
    refine ⟨m.twist j, (m.twist j).associative_iff.mpr fun a b c => ?_⟩
    have eq := (m.related_twist j).defect_change a b c
    rw [hj] at eq
    exact mul_right_cancel ((mul_right_cancel eq.symm).trans (one_mul _).symm)
  · rintro ⟨m,hm⟩
    rw [obstruction₃_eq m, m.defect_cocycle.cohomologyClass_eq_zero_iff]
    exact ⟨fun _ _ => 1, fun a b c => by simp [m.associative_iff.mp hm]⟩

end BraidedAutEquivClass
end CatLib
