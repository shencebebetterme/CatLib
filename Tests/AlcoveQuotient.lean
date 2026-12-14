import CatLib.TensorCategory.Ribbon.AlcoveQuotient

/-! # The open alcove as the simple classes of a quotient of tiltings -/

open CategoryTheory CategoryTheory.Limits CatLib

noncomputable section
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C} (d : AlcoveData r Λ)
  (h : d.Labels)

example : SchurGenerators ℂ (Subtype d.inside) d.Quotient := d.generators h

variable [HasFiniteBiproducts d.family.FullSubcategory]

example (i : Subtype d.inside) : Simple (d.line h i) :=
  Simple.of_iso (d.repIso h i).symm

include h in
example : Nat.card (SimpleClass d.Quotient) = Nat.card (Subtype d.inside) :=
  Nat.card_congr (d.simpleEquiv h).symm

variable [d.family.IsMonoidal] [RigidCategory d.family.FullSubcategory] [Finite (Subtype d.inside)]

example : FusionCategory ℂ d.Quotient := d.fusion h

example : BraidedCategory d.Quotient := inferInstance

example : ((r.toBraidingTwist.toPivotal.cyclicTrace ℂ).restrict d.family).project.Braided :=
  inferInstance

#print axioms CatLib.AlcoveData.fusion
#print axioms CatLib.AlcoveData.simpleEquiv
