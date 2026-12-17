/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:37:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductComparison
public import CatLib.FusionCategory.Grading.PicardProductPullback
public import CatLib.FusionCategory.Grading.ProductGauge
public import CatLib.FusionCategory.Grading.BrauerPicardClassification

/-!
# The fourth obstruction on classes of products

A change `J_g` of the bimodule categories transports a balanced
reassociation and preserves the pentagon scalar. Thus `O₄` is a function
on the `H²(G,Inv(Z(B)))` torsor. Each zero of that function gives an
extension, and its associators admit the `H³(G,kˣ)` action.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8, especially Theorems 8.8–8.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory TensorReassociation.GradedStructure
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P Q : PicardMultiplication k G B}

namespace ProductIso
variable (j : P.ProductIso Q)
include j

/-- Transport the existence of balanced reassociations between equivalent products. -/
theorem hasReassociation (v : Q.HasReassociation) : P.HasReassociation :=
  (j.pull_compatible v.choose_spec).hasReassociation

/-- The fourth obstruction is unchanged by equivalence of products,
even if the representatives of the bimodule classes are different. -/
theorem obstruction₄_congr (w : P.HasReassociation) (v : Q.HasReassociation) :
    P.obstruction₄ w = Q.obstruction₄ v :=
  j.obstruction₄_eq (j.intertwines_pull _) (j.pull_compatible v.choose_spec) v.choose_spec

end ProductIso

namespace AssociativeProducts
variable [IsAlgClosed k] [CharZero k] (m n : P.AssociativeProducts)

/-- The fourth class only depends on the isomorphism class of the product system. -/
theorem obstruction₄_congr (e : m.classOf = n.classOf) :
    (P.withProducts m.val).obstruction₄ m.property =
      (P.withProducts n.val).obstruction₄ n.property := by
  obtain ⟨j⟩ := (m.classOf_eq_iff_productIso n).mp e
  exact j.obstruction₄_congr m.property n.property

/-- The obstruction function on the product torsor. -/
def obstruction₄ : Classes P → groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  Quotient.lift (fun m : P.AssociativeProducts => (P.withProducts m.val).obstruction₄ m.property)
    fun m n h => m.obstruction₄_congr n (Quotient.sound h)

@[simp] theorem obstruction₄_classOf :
    obstruction₄ m.classOf = (P.withProducts m.val).obstruction₄ m.property := rfl

/-- A single product class lifts precisely when any one representative
admits balanced associators obeying all pentagons. -/
theorem obstruction₄_eq_zero_iff :
    obstruction₄ m.classOf = 0 ↔ Nonempty (P.withProducts m.val).CoherentReassociation :=
  obstruction₄_eq_zero_iff_coherent m.property

variable (x : Classes P)

/-- A zero of the obstruction function supplies actual associators on
the chosen representative. The choice of representative is immaterial. -/
def associator (v : obstruction₄ x = 0) : (P.withProducts x.out.val).CoherentReassociation :=
  Classical.choice (x.out.obstruction₄_eq_zero_iff.mp (by
    change obstruction₄ (Quotient.mk _ x.out) = 0
    rwa [Quotient.out_eq]))

/-- The bimodule data over a point of the zero locus of `O₄`. For finite
`G`, its `system` is a faithfully graded fusion category. -/
def extension (v : obstruction₄ x = 0) : InvertibleBimoduleClass.Extension P.classOf where
  products := P.withProducts x.out.val
  represents := rfl
  associator := associator x v

/-- For each unobstructed product class the remaining choices modulo
balanced tensorators form a third cohomology torsor. -/
@[instance_reducible] def associatorTorsor (v : obstruction₄ x = 0) :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (CoherentReassociation.Classes (P.withProducts x.out.val)) :=
  (associator x v).torsor

end AssociativeProducts
end CatLib.PicardMultiplication
