import CatLib.TensorCategory.Ribbon.SupportedDual

/-! # A finite family of simples in a possibly infinite braided category -/

open CatLib CategoryTheory MonoidalCategory
noncomputable section
variable {C : Type*} [Category* C] [TensorCategory ℂ C] [BraidedCategory C]
  (ss : ∀ X : C, IsFiniteSemisimple X)
  {I : Type*} [Finite I] (f : I ↪ SimpleClass C) (V : I → C)
  (p : ∀ i, (f i).rep ≅ V i) (u : I) (unit : V u ≅ 𝟙_ C)
  (mul : ∀ i j, simpleSupport (Set.range f) (V i ⊗ V j))

include ss p unit mul in
example (r : RibbonStructure C) : Nonempty (RibbonFusionCategory ℂ
    (simpleSupport (Set.range f)).FullSubcategory) :=
  ⟨simpleSupport.ribbonFusion ℂ _ ss
    (simpleSupport.Closed.ofTensorRange ℂ ss f V p u unit mul) r⟩

#print axioms simpleSupport.dual_tensor
#print axioms simpleSupport.Closed.ofTensorRange
