/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:59:18 +08:00
-/
import CatLib.FusionCategory.MugerGaussSums
import CatLib.FusionCategory.Witt.ProductGaussSums

/-! # Deligne and Müger products with no positivity assumption -/

open CategoryTheory CatLib CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

section
universe v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k E]
    {T : C × D ⥤ E} (h : TensorCategory.IsDeligneProduct k T)
    (r : RibbonStructure C) (s : RibbonStructure D) (t : RibbonStructure E)
    (ht : TensorCategory.IsProdTwist T r.θ s.θ t.θ)

-- No monoidal structure on the functor is needed to detect the level.
example [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)] :
    ribbonTwistLevelOver k t = Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) :=
  h.ribbonTwistLevelOver_eq_lcm r s t ht

-- Joint support is independent of choices of enumerations.
example [T.Monoidal] (hb : TensorCategory.IsProdBraided T) (P : k → k → Prop) :
    (∀ l : SimpleClass E, P (twistScalar k t l) (ribbonSimpleDimensionOver k t l)) ↔
      ∀ i : SimpleClass C, ∀ j : SimpleClass D,
        P (twistScalar k r i * twistScalar k s j)
          (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k s j) :=
  h.forall_twist_dimension r s t hb ht P

example : t.θ = h.prodTwist r.θ s.θ :=
  (h.eq_prodTwist_iff _ _ _).mpr ht
end

section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    [Fintype (SimpleClass S.Category)] [Fintype (SimpleClass S.centralizer.Category)]
    (r : RibbonStructure C) (h : (S.restrictRibbon r).IsModular k)

example (n : ℤ) : integerGaussSumOver k r n =
    integerGaussSumOver k (S.restrictRibbon r) n *
      integerGaussSumOver k (S.centralizer.restrictRibbon r) n :=
  S.muger_integerGaussSum r h n

example : ribbonTwistLevelOver k r =
    Nat.lcm (ribbonTwistLevelOver k (S.restrictRibbon r))
      (ribbonTwistLevelOver k (S.centralizer.restrictRibbon r)) :=
  S.muger_twistLevel r h
end

section
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {X Y Z : Witt.Model k}
    [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)] [Fintype (SimpleClass Z.C)]
    (p : Witt.Product X Y Z) (r : RibbonStructure X.C) (s : RibbonStructure Y.C)

example : negativeGaussSum k (p.ribbon r s) = negativeGaussSum k r * negativeGaussSum k s :=
  (p.gaussSums_of_pair r s _ (p.ribbon_pair r s)).2

example : (∑ i : SimpleClass Z.C, ribbonSimpleDimensionOver k (p.ribbon r s) i ^ 2) =
    (∑ i : SimpleClass X.C, ribbonSimpleDimensionOver k r i ^ 2) *
      (∑ i : SimpleClass Y.C, ribbonSimpleDimensionOver k s i ^ 2) := by
  simpa only [integerGaussSumOver_zero] using p.ribbon_integerGaussSumOver r s 0
end

#print axioms TensorCategory.IsDeligneProduct.eq_prodTwist_iff
#print axioms TensorCategory.IsDeligneProduct.forall_twist_dimension
#print axioms ClosedSimpleClasses.muger_integerGaussSum
#print axioms ClosedSimpleClasses.muger_twistLevel
#print axioms Witt.Product.ribbon_integerGaussSumOver
#print axioms Witt.Product.eq_ribbon_of_pair
