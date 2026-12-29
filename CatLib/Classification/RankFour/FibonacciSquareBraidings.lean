/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:54:48 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareBraided
public import CatLib.FusionCategory.Deligne.BraidingChoices
public import CatLib.FusionCategory.Fibonacci.BraidingRestriction

/-! # Four actual braidings on a fixed Fibonacci square

Before quotienting by equivalences, the two generator objects are
distinguished. The two restrictions can be chosen independently, and
there is no extra mixed crossing. This gives four braidings even for
the two tensor classes with interchangeable factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors
open CategoryTheory MonoidalCategory ClosedSimpleClasses DeligneTensorProduct
open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : SquareFactors C)

/-- Restrict to both full tensor subcategories, preserving the order of the generators. -/
def restrictions (b : BraidedCategory C) :
    BraidedCategory P.first.Category × BraidedCategory P.second.Category :=
  (P.first.braidingRestriction b,P.second.braidingRestriction b)

theorem restrictions_injective : Function.Injective P.restrictions := by
  intro b c h
  exact P.exact_pair.braiding_eq b c P.left (congrArg Prod.fst h) (congrArg Prod.snd h)

include P in
theorem card_braidings : Nat.card (BraidedCategory C) = 4 := by
  apply le_antisymm
  · let := finite_braidings ℂ P.first.Category
    let := finite_braidings ℂ P.second.Category
    have h := Nat.card_le_card_of_injective _ P.restrictions_injective
    rwa [Nat.card_prod,P.left.card_braidings,P.right.card_braidings] at h
  · obtain ⟨A,c,f,t,V,e⟩ := P.tensor_model
    have h := card_braidings_le ℂ V.first.Category V.second.Category (e.trans V.tensor_product.symm)
    rwa [V.left.card_braidings,V.right.card_braidings] at h

/-- An arbitrary pair of braidings extends in exactly one way. -/
def braidingsEquiv :
    BraidedCategory C ≃ BraidedCategory P.first.Category × BraidedCategory P.second.Category := by
  let := finite_braidings ℂ P.first.Category
  let := finite_braidings ℂ P.second.Category
  exact Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨P.restrictions_injective,by rw [P.card_braidings,Nat.card_prod,
      P.left.card_braidings,P.right.card_braidings]⟩)

theorem existsUnique_braiding (x : BraidedCategory P.first.Category)
    (y : BraidedCategory P.second.Category) :
    ∃! b : BraidedCategory C, P.first.braidingRestriction b = x ∧ P.second.braidingRestriction b = y := by
  have e : ∃! b, P.restrictions b = (x,y) := P.braidingsEquiv.bijective.existsUnique (x,y)
  simpa only [restrictions,Prod.mk.injEq] using e

/-- The two ordered twists from a braiding on the fixed category. -/
def phases (b : BraidedCategory C) : ℂ × ℂ :=
  (P.left.value (P.first.braidingRestriction b),P.right.value (P.second.braidingRestriction b))

theorem phases_eq [b : BraidedCategory C] (r : RibbonStructure C) :
    P.phases b = (twistScalar ℂ r (P.index 1),twistScalar ℂ r (P.index 2)) :=
  Prod.ext ((P.left.value_eq (P.first.restrictRibbon r)).trans (P.factor_twist r 1 (.inl rfl)))
    ((P.right.value_eq (P.second.restrictRibbon r)).trans (P.factor_twist r 2 (.inr rfl)))

/-- These ordered twists classify braidings by literal equality. -/
theorem braiding_iff (b c : BraidedCategory C) : b = c ↔ P.phases b = P.phases c := by
  refine ⟨congrArg _,fun h => ?_⟩
  exact P.restrictions_injective (Prod.ext
    (P.left.value_injective (congrArg Prod.fst h)) (P.right.value_injective (congrArg Prod.snd h)))

/-- Equivalence can identify two different braidings only by interchanging factors. -/
theorem braided_equiv_iff (b c : BraidedCategory C) :
    @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c ↔
      b = c ∨ P.phases b = (P.phases c).swap := by
  let r : @RibbonStructure C _ _ b _ := letI := b; P.ribbon.some
  let s : @RibbonStructure C _ _ c _ := letI := c; P.ribbon.some
  rw [@braided_iff C C _ _ _ _ _ _ P P b c r s,P.braiding_iff b c,@phases_eq C _ _ _ P b r,@phases_eq C _ _ _ P c s]
  simp only [twists,Sym2.eq_iff,Subtype.mk.injEq,Prod.mk.injEq,Prod.swap_prod_mk]

def ribbonChoicesEquiv (P : SquareFactors C) : RibbonChoices C ≃ BraidedCategory C :=
  letI : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun b => letI := b; @uniqueOfSubsingleton _ P.uniqueRibbon P.ribbon.some
  Equiv.sigmaUnique _ _

include P in
theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 4 :=
  (Nat.card_congr P.ribbonChoicesEquiv).trans P.card_braidings

end CatLib.Fibonacci.SquareFactors
