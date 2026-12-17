/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:01:33 +08:00
-/
import CatLib.TensorCategory.Module.PrecompositionFaithful

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction CatLib
open CatLib.DualModuleCategory

#check regular_isFaithfulModuleCategory
#check faithful_precomposition_orbit
#check precompositionFaithful
#check precompositionFaithfulRegular
#check regularMoritaImage

#print axioms regular_isFaithfulModuleCategory
#print axioms faithful_precomposition_orbit
#print axioms precompositionFaithful
#print axioms precompositionFaithfulRegular
#print axioms regularMoritaImage

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "R" => RightExactModuleFunctor C M C k

-- The inverse construction can use the same orbit criterion, including when
-- the object universe of M is larger than the original Hom universe.
example (h : IsExactModuleAction C M) : ∃ F : R, (actionRight D F).Faithful := by
  let := regularLinearModuleCategory (C := C) k
  let := reverseFiniteMultitensorOfExact k h
  let := RightExactModuleFunctor.abelian k C M C
  obtain ⟨_, _, _, faithful⟩ := regularMoritaImage k h
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k h).rigid
  exact faithful.exists_faithful_actionRight k

example (h : IsExactModuleAction C M) :
    letI := regularLinearModuleCategory (C := C) k
    letI := RightExactModuleFunctor.abelian k C M C
    Nonempty (FiniteMultitensorCategory k (DualModuleCategory D R k)ᴹᵒᵖ) := by
  let := regularLinearModuleCategory (C := C) k
  let := reverseFiniteMultitensorOfExact k h
  let := RightExactModuleFunctor.abelian k C M C
  obtain ⟨_, _, exactR, _⟩ := regularMoritaImage k h
  exact ⟨reverseFiniteMultitensorOfExact k exactR⟩
