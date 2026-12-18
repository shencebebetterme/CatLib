/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:00:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedReduction
public import CatLib.FusionCategory.Frobenius.RigidIntegrality
public import CatLib.FusionCategory.Frobenius.Pivotal

/-! # Theorem 1.1 from the external inputs in monodromy coordinates

All four inputs are propositions, not new Lean axioms. The geometric
ones include the comparisons to the disk presentations, path integrals
and local restriction maps used here. See the dependency audit in
`papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/README.md`.
-/

@[expose] public section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory External FusionCenter

/-- The simple-color braid spectrum, including all degrees by padding. -/
theorem proposition41_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : Proposition41 :=
  proposition41_of_ordered (configuration eg) pure sec inj

/-- Power bounds at every finite place for every spherical center. -/
theorem central_bounds_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : AllCentralBounds :=
  central_bounds_of_proposition41 (proposition41_of_references eg pure sec inj)

/-- The general categorical statement, without any extra structure on C. -/
theorem divisibility_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  divisibility_of_proposition41 (proposition41_of_references eg pure sec inj) C

/-- Burciu, Palcoux and Shen v4, Theorem 1.1, equation (1.1), conditional on
[6], [13], [14] with the geometric comparisons described in the inputs. -/
theorem theorem11_of_references {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X)
    (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_references eg pure sec inj C s X u

/-- The equivalence stated immediately after (1.1). -/
theorem squared_iff_positive_root {C : Type*} [Category* C] [FusionCategory ℂ C]
    (D : ℂ) (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (D ^ 2 / squaredNormOfIso ℂ u) ↔
      IsIntegral ℤ (D / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨r,hr,eq⟩ := squaredNormOfIso_positive (simpleDoubleDualIso (C := C) ℂ)
    (SimpleClass.of X)
  have hu := (squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) _ u).symm.trans eq
  have e : (D / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) ^ 2 =
      D ^ 2 / squaredNormOfIso ℂ u := by
    rw [div_pow,hu,Complex.ofReal_re,← Complex.ofReal_pow,Real.sq_sqrt hr.le]
  rw [← e]
  exact ⟨IsIntegral.of_pow (by decide : 0 < 2),fun h => h.pow 2⟩

/-- All three assertions of Theorem 1.1. A pivot is quantified only
in the last clause. The category may have arbitrary universes. -/
theorem theorem11_full_of_references {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X)
    (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) ∧
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (categoricalDimOfIso ℂ s / pivotalDimension ℂ p X) := by
  let := SimpleClass.fintype ℂ C
  have h := divisibility_of_references eg pure sec inj C
  exact ⟨h s X u,(squared_iff_positive_root _ X u).mp (h s X u),fun p => h.pivotal p s X⟩

end CatLib.Frobenius.Palcoux
