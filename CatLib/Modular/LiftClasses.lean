/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:54:45 +08:00
-/
module

public import CatLib.Modular.LiftEquations
public import CatLib.FusionCategory.Deformation.TensoratorGaugeIdeal
public import CatLib.FusionCategory.Deformation.BraidedTensoratorGauge

/-! # Monoidal isomorphism classes of lifts

A braided equivalence inducing the specified labels already respects the
given twists. For any fixed linear model, the corresponding fiber of
equivalence classes is exactly the gauge quotient of the solution space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DavydovYetter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]

namespace ModularDataEquiv
open LinearBraidedEquivalence BraidedSolution

variable [IsAlgClosed k] {r : RibbonStructure C} {s : RibbonStructure D}
    (e : ModularDataEquiv k r s)

variable (E : C ≌ D) [E.functor.Linear k]
    (a : SimpleClass.equivOfEquivalence E = e.labels)

/-- Turn a solution on the chosen linear model into a lift class. -/
def classOfSolution (x : BraidedSolution k E.functor) : e.LiftClass :=
  ⟨⟦LinearBraidedEquivalence.ofStructure k E (structureOf k E.functor (e.unit_image E a) x)⟧,a⟩

omit [IsAlgClosed k] in
theorem classOfSolution_eq (x y : BraidedSolution k E.functor) :
    e.classOfSolution E a x = e.classOfSolution E a y ↔
      (gaugeSetoid k E.functor (e.unit_image E a)).r x y := by
  rw [Subtype.ext_iff]
  exact Quotient.eq.trans
    (gauge_iff_isMonoidal k E.functor (e.unit_image E a) x y _ _
      (structureOf_spec k E.functor (e.unit_image E a) x)
      (structureOf_spec k E.functor (e.unit_image E a) y)).symm

/-- The gauge equations test whether two solutions produce the same lift. -/
theorem classOfSolution_eq_iff_proper (x y : BraidedSolution k E.functor) :
    e.classOfSolution E a x = e.classOfSolution E a y ↔
      (letI := E.functor.additive_of_preserves_binary_products
       letI := finite_end k E.functor
       gaugeIdeal k x.val y.val ≠ ⊤) := by
  let := E.functor.additive_of_preserves_binary_products
  let := finite_end k E.functor
  exact (e.classOfSolution_eq E a x y).trans (compatible_iff_proper k x.val y.val)

theorem classOfSolution_surjective : Function.Surjective (e.classOfSolution E a) := by
  rintro ⟨q,h⟩
  revert h
  refine Quotient.inductionOn q ?_
  intro L l
  obtain ⟨b,i⟩ := L.transfer_labels E (l.trans a.symm)
  let x := BraidedSolution.ofStructure k E.functor (e.unit_image E a) b
  refine ⟨x, Subtype.ext ?_⟩
  apply Eq.symm
  refine (Quotient.sound (s := LinearBraidedEquivalence.setoid) i).trans ?_
  exact Quotient.sound ((gauge_iff_isMonoidal k E.functor (e.unit_image E a) x x b _
    rfl (structureOf_spec k E.functor (e.unit_image E a) x)).mp
      ((gaugeSetoid k E.functor (e.unit_image E a)).refl x))

include a in
/-- At most one class lifts the data exactly when any pair of solutions
has proper gauge ideal. The solution set itself may be empty. -/
theorem subsingleton_iff_gauge : Subsingleton e.LiftClass ↔
    (letI := E.functor.additive_of_preserves_binary_products
     letI := finite_end k E.functor
     ∀ x y : BraidedSolution k E.functor, gaugeIdeal k x.val y.val ≠ ⊤) := by
  constructor
  · exact fun _ x y => (e.classOfSolution_eq_iff_proper E a x y).mp (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun p q => ?_⟩
    obtain ⟨x,rfl⟩ := e.classOfSolution_surjective E a p
    obtain ⟨y,rfl⟩ := e.classOfSolution_surjective E a q
    exact (e.classOfSolution_eq_iff_proper E a x y).mpr (h x y)

/-- Exactly the gauge classes of solutions, for any choice of linear model. -/
def solutionEquiv :
    Quotient (gaugeSetoid k E.functor (e.unit_image E a)) ≃ e.LiftClass := by
  let f := Quotient.lift (e.classOfSolution E a)
    (s := gaugeSetoid k E.functor (e.unit_image E a))
    (fun x y h => (e.classOfSolution_eq E a x y).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun p q h => Quotient.sound ((e.classOfSolution_eq E a p q).mp h)
  · intro z
    obtain ⟨x,h⟩ := e.classOfSolution_surjective E a z
    exact ⟨Quotient.mk _ x,h⟩

/-- Characteristic zero enters here for the finiteness of tensorators up
to gauge. The lift and gauge criteria themselves work in all characteristics. -/
theorem finite_liftClass [CharZero k] : Finite e.LiftClass := by
  let := e.linearEquivalence.functor.additive_of_preserves_binary_products
  have := finite_braided_solutions k e.linearEquivalence.functor
    (e.unit_image _ e.linearEquivalence_labels)
  exact Finite.of_equiv _ (e.solutionEquiv _ e.linearEquivalence_labels)

end ModularDataEquiv
end CatLib
