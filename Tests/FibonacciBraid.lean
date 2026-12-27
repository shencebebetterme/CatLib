/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:50:08 +08:00
-/
import CatLib.FusionCategory.Braid.Fibonacci
import CatLib.FusionCategory.Braid.Muger
import CatLib.RepresentationTheory.JointDensity
import CatLib.Models.Fibonacci.Fusion

/-! The diagonal Fibonacci anyon in a braided Deligne product. -/

open CategoryTheory MonoidalCategory CatLib CatLib.Frobenius CatLib.Fibonacci
open BraidPadding Matrix Module
attribute [local instance] productBraiding Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

local notation "F" => CatLib.Fibonacci.Category

example {E : Type*} [CategoryTheory.Category.{0} E] [FusionCategory ℂ E] [BraidedCategory E]
    {T : F × F ⥤ E} [T.Braided] (hT : TensorCategory.IsDeligneProduct ℂ T)
    {n : ℕ} (hn : 4 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (T.obj (𝟙_ F, tauLine) ⟶ word (T.obj (tauLine, tauLine)) n)) :
    ∃ M ∈ specialUnitaryGroup ι ℂ,
      M ∉ closure (Set.range fun g => LinearMap.toMatrix b b
        (braidMultiplicityAction ℂ (T.obj (tauLine, tauLine)) (T.obj (𝟙_ F, tauLine)) n g)) := by
  let : Simple tauLine := GradedVec.simple_line ℂ Label.tau
  exact fibonacci_product_not_dense hT tauTensorTau tauTensorTau hn b

#print axioms CatLib.exists_specialUnitary_notMem_closure_of_tprod
#print axioms CatLib.ClosedSimpleClasses.braidMultiplicityEquiv
#print axioms CatLib.Frobenius.fibonacci_product_not_dense

open scoped Kronecker

-- Joint density on the two factors yields irreducibility on the same
-- sector as the preceding obstruction.
example {E : Type*} [CategoryTheory.Category.{0} E] [FusionCategory ℂ E] [BraidedCategory E]
    {T : F × F ⥤ E} [T.Braided] (hT : TensorCategory.IsDeligneProduct ℂ T)
    {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (a : Basis ι ℂ (𝟙_ F ⟶ word tauLine n)) (b : Basis κ ℂ (tauLine ⟶ word tauLine n))
    (h : ∀ A ∈ specialUnitaryGroup ι ℂ, ∀ B ∈ specialUnitaryGroup κ ℂ,
      A ⊗ₖ B ∈ closure (Set.range fun g =>
        LinearMap.toMatrix a a (braidMultiplicityAction ℂ tauLine (𝟙_ F) n g) ⊗ₖ
        LinearMap.toMatrix b b (braidMultiplicityAction ℂ tauLine tauLine n g))) :
    Representation.IsIrreducible
      (braidMultiplicityAction ℂ (T.obj (tauLine, tauLine)) (T.obj (𝟙_ F, tauLine)) n) :=
  isIrreducible_of_joint_specialUnitary_tprod
    (DiskMap.exteriorEquiv T tauLine (𝟙_ F) tauLine tauLine n hT) a b h

#print axioms CatLib.isIrreducible_of_joint_specialUnitary_tprod
