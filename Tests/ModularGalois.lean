/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:31:06 +08:00
-/
import CatLib.Classification.Modular.GaloisPositive
import CatLib.Classification.Modular.GaloisRecognition

/-! Regression tests for simultaneous conjugacy. The Klein checks
exercise the change of basis and the signs. The pair test checks
that two Fibonacci factors cannot use independent automorphisms. -/

open CatLib CategoryTheory FusionCenter
noncomputable section
namespace ModularGaloisTest

example : Nat.card (RealizedMatrices.GaloisClasses 4) = 19 :=
  RealizedMatrices.exact_galois_counts.2.2.2.1

example : Nat.card (ModularRankModel.GaloisBraidedClasses.{2} 4) = 10 :=
  congrArg Prod.fst LowRankModular.exact_galois_counts.{2}.2.2.2.1

example : OrbitSizes (RealizedMatrices.GaloisOrbit 3) {2,6,8,8} :=
  LowRankModular.matrix_orbit_sizes (by decide) (by decide)

example : OrbitSizes (ModularRankModel.RibbonOrbit.{2} 5) {2,4,4,6,10} :=
  (LowRankModular.galois_orbit_sizes (by decide) (by decide)).2

section Klein
open LowRankPointed.Shape FusionTable.RibbonRealization

example : RibbonOrbit kleinFour.rule.entry.laws
    (kleinFour.ribbonParameters ⟨3,⟨1,by decide⟩⟩)
    (kleinFour.ribbonParameters ⟨3,⟨2,by decide⟩⟩) := by
  rw [kleinFour.ribbon_orbit_iff,kleinFour.signOrbit_iff]
  decide +kernel

example : ¬ RibbonOrbit kleinFour.rule.entry.laws
    (kleinFour.ribbonParameters ⟨0,0⟩)
    (kleinFour.ribbonParameters ⟨0,⟨1,by decide⟩⟩) := by
  rw [kleinFour.ribbon_orbit_iff,kleinFour.signOrbit_iff]
  decide +kernel

end Klein

example (x y : FifthRootPairs.Root) (ne : x ≠ y) :
    ¬ FifthRootPairs.Related s(x,x) s(x,y) := by
  rintro ⟨σ,h⟩
  have e : FifthRootPairs.conjugate σ x = FifthRootPairs.conjugate σ y := by
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
    · exact a.symm.trans b
    · exact b.symm.trans a
  exact ne (Subtype.ext (σ.injective (congrArg Subtype.val e)))

example (P Q : Ising.ModularModel) (h : Ising.spinIndicator P = -Ising.spinIndicator Q) :
    ¬ ∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon := by
  rw [Ising.orbit_iff_indicator,h]
  have q := Ising.spinIndicator_sq Q
  rcases sq_eq_one_iff.mp q with e|e <;> rw [e] <;> norm_num

example {n : ℕ} (A : RealizedMatrices n) {i : Fin n} (h : A.S A.vacuum i = -1) :
    ¬ A.orbit.AdmitsPositive :=
  fun p => A.no_positive_of_neg_one i h (A.orbit_admitsPositive_iff.mp p)

example {n : ℕ} (A : RealizedMatrices n) (p : A.Positive) :
    Polynomial.aeval (∑ i, (A.fusionTable.fpDim i : ℂ))
      (minpoly ℤ (∑ i, A.S A.vacuum i)) = 0 :=
  A.orbit_positive_iff_root.mp ⟨A,rfl,p⟩

variable {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {s : RibbonStructure D}

example (E : LinearBraidedEquivalence ℂ C D)
    (d : ∀ i, ribbonSimpleDimension r i = ribbonSimpleDimension s
      (SimpleClass.mapEquivalence E.equiv.functor i)) :
    TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ :=
  (E.preservesTwist_iff_dimensions r s).mpr d

example (hm : r.IsModular ℂ) (h : Nat.card (SimpleClass C) ≤ 5)
    (σ : ℂ ≃+* ℂ) (f : SimpleClass C ≃ SimpleClass D)
    (u : f (fusionUnitClass ℂ) = fusionUnitClass ℂ)
    (a : ∀ i j, r.sMatrix ℂ i j = σ (s.sMatrix ℂ (f i) (f j)))
    (t : ∀ i, twistScalar ℂ r i = σ (twistScalar ℂ s (f i))) :
    RibbonStructure.EquivalentAfterConjugation (k := ℂ) r s σ :=
  (RibbonStructure.equivalentAfterConjugation_iff hm h σ).mpr ⟨f,u,a,t⟩

end ModularGaloisTest

#print axioms RibbonStructure.lift_conjugate
#print axioms LowRankPointed.Shape.orbits
#print axioms Ising.orbit_iff_indicator
#print axioms Fibonacci.Square.orbits
#print axioms LowRankModular.galois_orbit_sizes
#print axioms ModularRankModel.galoisMatrixEquiv
#print axioms RealizedMatrices.exact_galois_counts
#print axioms RealizedMatrices.orbit_positive_iff_root
#print axioms RibbonStructure.positive_conjugate_iff_root
