/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:13:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.MultifusionSemisimpleDual
public import CatLib.TensorCategory.Module.ExactDual

/-! # Multifusion structure on the dual of a semisimple module

Projectivity in a semisimple module category gives exactness of the
action. Combine the finite multitensor structure of the exact dual with
semisimplicity of its underlying category of module endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
universe v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{v} C] [MultifusionCategory k C]
    {M : Type*} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- Duality of semisimple modules preserves multifusion, without a
simplicity assumption on either unit. -/
@[instance_reducible] def multifusionOfSemisimple (ss : ∀ m : M, IsFiniteSemisimple m) :
    MultifusionCategory k (DualModuleCategory C M k) := by
  let D := DualModuleCategory C M k
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  let := finiteMultitensorOfExact k ex
  let := (finiteMultitensorOfExact k ex).rigid
  let := RightExactModuleFunctor.abelian k C M M
  let e := unmopEquiv (RightExactModuleFunctor C M M k)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have sem := isFiniteSemisimple_of_equivalence e
    (endofunctors_semisimple_of_multifusion (C := C) k ss)
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := IsMultifusionCategory.ofSemisimple k D sem
  exact MultifusionCategory.ofExisting k D

end CatLib.DualModuleCategory
