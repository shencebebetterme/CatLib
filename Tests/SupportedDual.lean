/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:38:40 +08:00
-/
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
