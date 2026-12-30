/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:31:08 +08:00
-/
module

public import CatLib.FusionCategory.ResizeUniverses
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.RankFiniteness.Transport

/-! # Braided fusion models in prescribed universes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe v v' u

/-- Present a braided fusion category with any choice of object
universe and any Hom universe containing a copy of the field. -/
theorem BraidedFusionCategory.exists_model_of_small_field (k : Type u) [Field k]
    [Small.{v'} k] (C : Type*) [Category* C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type v) (_ : Category.{v'} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k B C) := by
  obtain ⟨B,c,f,e,l,⟨m⟩⟩ := FusionCategory.exists_model_of_small_field.{v,v'} k C
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := BraidedCategory.ofFullyFaithful e.functor
  let : e.functor.Braided := TensorCategory.braidedOfFullyFaithful e.functor
  exact ⟨B,c,BraidedFusionCategory.ofExisting k B,⟨{ equiv := e }⟩⟩

/-- Both the object and morphism universes may be prescribed independently
above the universe of the ground field. -/
theorem BraidedFusionCategory.exists_model_in_universes (k : Type u) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (max v u)) (_ : Category.{max v' u} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k B C) :=
  BraidedFusionCategory.exists_model_of_small_field.{max v u,max v' u} k C

/-- Choose the object universe of a braided fusion model independently of the
universes of the original category. Its morphisms live in the ground field universe. -/
theorem BraidedFusionCategory.exists_model_in (k : Type u) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (max v u)) (_ : Category.{u} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k B C) :=
  BraidedFusionCategory.exists_model_in_universes.{v,0} k C

/-- Pull back the braiding to a standard tensor model. The functor out of
the model retains the tensor structure used to transport the braiding. -/
theorem BraidedFusionCategory.exists_standard_model (k : Type u) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k B C) :=
  BraidedFusionCategory.exists_model_in.{u+1} k C

end CatLib
