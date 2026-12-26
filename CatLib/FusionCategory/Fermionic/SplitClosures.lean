/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:01:37 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.SplitFactors
public import CatLib.FusionCategory.Fermionic.LevelTwo
public import CatLib.FusionCategory.Fermionic.UnitaryExistence

/-! # Sixteen closures for every split super-modular category -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

set_option synthInstance.maxSize 4096
variable {D : Witt.Model ℂ}

/-- Specialization of the classification to a split base. -/
theorem split_equivalence (_s : Split B) (x : Extends B X) (y : Extends B Y)
    (w : classOf X = classOf Y) : RibbonEquivalent X Y :=
  (x.ribbon_iff_class y).mpr w

/-- The product family consists of actual extensions and exhausts the
ribbon equivalence classes, with a unique index for each extension. -/
theorem split_products (e : LinearBraidedEquivalence ℂ D.tensorSVec.C B.C) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, FermionicFour (U i) (Ising.ζ ^ i.val) ∧
      HasUnitary (U i) ∧ Extends B (D.tensor (U i))) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (D.tensor (U i)) := by
  obtain ⟨A,c,u,⟨f⟩,_,U,p,_⟩ := sVec_sixteen
  have ext (i : Fin 16) : Extends B (D.tensor (U i)) := by
    obtain ⟨⟨j,_⟩,_,_⟩ := unitary_iff.mp (p i).1
    let a : LinearBraidedEmbedding ℂ (SVec ℂ) A.C :=
      { F := f.equiv.functor, ff := f.equiv.fullyFaithfulFunctor }
    exact product_closure (E := U i) e (a.trans j) (p i).2.dim
  have cl (i : Fin 16) : classOf (D.tensor (U i)) =
      classOf D + i.val • classOf Ising.model := by
    obtain ⟨V,v,t⟩ := representatives i.val
    rw [tensor_class, ((p i).2.class_eq v).trans t]
  exact ⟨U, fun i => ⟨(p i).2,(unitary_iff.mp (p i).1).2.1,ext i⟩, exhausts_of_cycle ext cl⟩

set_option linter.unusedVariables false in
/-- Corollary 3.12, as a specialization of the general unitary theorem.
For the explicit tensor product formula use `split_products`. -/
theorem split_sixteen [CStarCategory B.C] [UnitaryMonoidalCategory B.C]
    (e : LinearBraidedEquivalence ℂ D.tensorSVec.C B.C) (a : HasUnitary D)
    (p : IsPseudoUnitary D.C) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i) :=
  unitary_sixteen B

end CatLib.Fermionic
