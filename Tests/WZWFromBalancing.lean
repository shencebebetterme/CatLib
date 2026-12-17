/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:10:57 +08:00
-/
import CatLib.Modular.WZW.FromBalancing

/-! # Hopf links from twists and tensor products with negligible complements -/

open CategoryTheory MonoidalCategory CatLib CatLib.WZW

example (t : DynkinType) (k : ℕ)
    {C : Type*} [Category* C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] (r : RibbonStructure C) (V : Weight t k → C)
    (twist : ∀ i, r.θ.hom.app (V i) = i.twist • 𝟙 (V i))
    (dim : ∀ i, (r.trace (𝟙 (V i))).asHom = (i.qdim : ℂ) • 𝟙 (𝟙_ C))
    (a b : Weight t k) (split : TensorSplit t k r V a b) :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      (r.trace (doubleBraiding (V a) (V b)).hom).asHom =
        t.normalizedS k a b • 𝟙 (𝟙_ C) :=
  hopfLink_of_split t k r V twist dim a b split

#print axioms RibbonStructure.trace_twist_split
#print axioms RibbonStructure.trace_twist_tensor
#print axioms trace_twist_of_split
#print axioms hopfLink_of_split
