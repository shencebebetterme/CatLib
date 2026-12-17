/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:46:17 +08:00
-/
import CatLib.TensorCategory.Module.CompositionExact
import CatLib.TensorCategory.Module.FiniteFunctorCategory

open CatLib CategoryTheory Limits MonoidalCategory
open CatLib.RightExactModuleFunctor

#check RightExactModuleFunctor.composition
#check RightExactModuleFunctor.AdjunctionData.precomposeAdjunction
#check RightExactModuleFunctor.AdjunctionData.postcomposeAdjunction
#check RightExactModuleFunctor.leftAdjointData
#check RightExactModuleFunctor.rightAdjointData
#check RightExactModuleFunctor.precompose_hasAdjoints
#check RightExactModuleFunctor.postcompose_hasAdjoints
#check RightExactModuleFunctor.composition_biexact
#check RightExactModuleFunctor.rigid
#check RightExactModuleFunctor.dualRigid

universe v
variable (k : Type*) [Field k] {C M N P : Type*} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsMultitensorCategory k C]
  [FiniteAbelianCategory k C]
  [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
  [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P] [LinearModuleCategory C P k]
  [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [FiniteAbelianCategory k P]

example (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (hP : IsExactModuleAction C P) (G : RightExactModuleFunctor C N P k) :
    letI := RightExactModuleFunctor.abelian k C M N
    letI := RightExactModuleFunctor.abelian k C M P
    let F := (RightExactModuleFunctor.composition k C M N P).obj G
    ∀ S : ShortComplex (RightExactModuleFunctor C M N k), S.ShortExact →
      (letI := ((composition_biexact k hM hN hP).1 G).1
       (S.map F).ShortExact) := by
  let := RightExactModuleFunctor.abelian k C M N
  let := RightExactModuleFunctor.abelian k C M P
  intro F S h
  obtain ⟨_, _⟩ := (composition_biexact k hM hN hP).1 G
  exact h.map_of_exact F

#print axioms CatLib.RightExactModuleFunctor.composition_biexact
#print axioms CatLib.RightExactModuleFunctor.rigid
#print axioms CatLib.RightExactModuleFunctor.dualRigid
