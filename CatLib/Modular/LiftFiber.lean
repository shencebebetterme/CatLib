/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:10:58 +08:00
-/
module

public import CatLib.Modular.LiftClasses
public import CatLib.Modular.RibbonAction

/-! # Fibers and uniqueness of modular-data lifts

Whenever one lift exists, postcomposition by the target simple kernel
is free and transitive on its isomorphism classes. In the automorphism
case one can test injectivity using only the identity linear functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DavydovYetter
open LinearBraidedEquivalence BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    {r : RibbonStructure C} {s : RibbonStructure D}

namespace ModularDataEquiv

variable (e : ModularDataEquiv k r s)

/-- With a base lift, the only ambiguity is a target autoequivalence
fixing all simple labels. -/
def kernelEquiv (x : e.LiftClass) : simpleKernel k D ≃ e.LiftClass :=
  LabelFiber.kernelEquiv x

theorem unique_iff (h : e.Lifts) :
    Subsingleton e.LiftClass ↔ FaithfulSMul (BraidedAutEquivClass k D) (SimpleClass D) :=
  LabelFiber.subsingleton_iff (e.nonempty_liftClass.mpr h)

/-- An exact existence-and-uniqueness test for the prescribed labels. -/
theorem unique_lift_iff : Nonempty (Unique e.LiftClass) ↔
    e.liftIdeal ≠ ⊤ ∧ FaithfulSMul (BraidedAutEquivClass k D) (SimpleClass D) := by
  rw [← e.lifts_iff_liftIdeal]
  constructor
  · rintro ⟨u⟩
    have h := e.nonempty_liftClass.mp ⟨u.default⟩
    exact ⟨h,(e.unique_iff h).mp inferInstance⟩
  · rintro ⟨h,c⟩
    let := (e.unique_iff h).mpr c
    let w := e.nonempty_liftClass.mpr h
    exact ⟨uniqueOfSubsingleton (Classical.choice w)⟩

end ModularDataEquiv
namespace RibbonStructure

variable (r)

/-- Every data automorphism lifts precisely when no permutation has
unit equation ideal. -/
theorem autoToData_surjective_iff :
    Function.Surjective (r.autoToData k) ↔
      ∀ e : ModularDataEquiv k r r, e.liftIdeal ≠ ⊤ :=
  forall_congr' fun e => (r.mem_range_autoToData e).trans e.lifts_iff_liftIdeal

/-- The linear identity functor supplies the fiber over the identity,
including all its nontrivial possible tensorators. -/
def kernelSolutionEquiv :
    Quotient (BraidedSolution.gaugeSetoid k (𝟭 C) ⟨Iso.refl _⟩) ≃ (r.autoToData k).ker :=
  letI : (CategoryTheory.Equivalence.refl : C ≌ C).functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  let e : ModularDataEquiv k r r := 1
  (e.solutionEquiv CategoryTheory.Equivalence.refl (Equiv.ext SimpleClass.of_rep)).trans
    (r.fiberEquivLiftClass e).symm

/-- An equation test for triviality of the kernel. There is always at
least one solution on the identity, namely the identity tensorator. -/
theorem autoToData_injective_iff_gauge :
    Function.Injective (r.autoToData k) ↔
      (letI := finite_end k (𝟭 C)
       ∀ x y : BraidedSolution k (𝟭 C), gaugeIdeal k x.val y.val ≠ ⊤) := by
  let : (CategoryTheory.Equivalence.refl : C ≌ C).functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  let e : ModularDataEquiv k r r := 1
  have h : e.Lifts := (r.mem_range_autoToData e).mp (Subgroup.one_mem _)
  exact (r.autoToData_injective_iff.trans (e.unique_iff h).symm).trans
    (e.subsingleton_iff_gauge CategoryTheory.Equivalence.refl (Equiv.ext SimpleClass.of_rep))

theorem finite_autoToData_ker [CharZero k] : Finite (r.autoToData k).ker := by
  have := finite_braided_solutions k (𝟭 C) ⟨Iso.refl _⟩
  exact Finite.of_equiv _ r.kernelSolutionEquiv

end RibbonStructure
end CatLib
