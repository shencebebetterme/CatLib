/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balanced.Equivalence
public import CatLib.TensorCategory.Functor.Equivalence
public import CatLib.TensorCategory.Braided.Equivalence

@[expose] public section
/-! # Properties of equivalences of linear monoidal categories -/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CatLib.FusionCategory

open CategoryTheory MonoidalCategory

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

section Ribbon

variable [RightRigidCategory C] [RibbonStructure C] [RightRigidCategory D] [RibbonStructure D]
  [RightRigidCategory E] [RibbonStructure E]

/-- The braided structure of a ribbon functor. -/
@[instance_reducible]
def IsRibbonFunctor.braided {F : C ⥤ D} [F.Monoidal] (hF : IsRibbonFunctor F) : F.Braided where
  braided := hF.map_braiding

end Ribbon

end Braided

end CatLib.FusionCategory
