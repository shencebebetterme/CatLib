/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:31:08 +08:00
-/
module

public import CatLib.FusionCategory.Resize
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.RankFiniteness.Transport

/-! # Braided fusion models in the universes of the ground field -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe v u

/-- Choose the object universe of a braided fusion model independently of the
universes of the original category. Its morphisms live in the ground field universe. -/
theorem BraidedFusionCategory.exists_model_in (k : Type u) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (max v u)) (_ : Category.{u} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k B C) := by
  obtain ⟨B,c,f,e,lin,⟨mon⟩⟩ := FusionCategory.exists_model_in.{v} k C
  let := e.inverseMonoidal
  let := BraidedCategory.ofFullyFaithful e.inverse
  let : e.symm.functor.Braided := TensorCategory.braidedOfFullyFaithful e.inverse
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  exact ⟨B,c,BraidedFusionCategory.ofExisting k B,⟨{ equiv := e.symm }⟩⟩

/-- Pull back the braiding to a standard tensor model. The functor out of
the model retains the tensor structure used to transport the braiding. -/
theorem BraidedFusionCategory.exists_standard_model (k : Type u) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k B C) :=
  BraidedFusionCategory.exists_model_in.{u+1} k C

end CatLib
