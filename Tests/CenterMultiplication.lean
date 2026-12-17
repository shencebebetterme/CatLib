/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:04:21 +08:00
-/
import CatLib.FusionCategory.Morita.CenterMultiplication

/-! # Center transport and multiplication of invertible bimodule classes -/

noncomputable section
open CategoryTheory CatLib

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

section
variable {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    (a : M.HasInverse) (b : N.HasInverse) (d : P.HasInverse)

include T in
example : ∃ i : d.centerEquivalence.equiv.functor ≅
    a.centerEquivalence.equiv.functor ⋙ b.centerEquivalence.equiv.functor, i.hom.IsMonoidal :=
  T.centerEquivalence_isomorphic a b d

end

open InvertibleBimoduleClass

example (x y z : InvertibleBimoduleClass.{u+1,u} k C C) (t : IsProduct x y z) :
    z.centerAction = x.centerAction * y.centerAction := t.centerAction_eq

example (x : InvertibleBimoduleClass.{u+1,u} k C C) :
    IsProduct x (regular k C) x := isProduct_regular x

example {G : Type*} [Group G] (c : G → InvertibleBimoduleClass.{u+1,u} k C C)
    (T : IsMultiplicative c) (g h : G) :
    T.centerHom (g * h) = (c g).centerAction * (c h).centerAction := map_mul _ _ _

#print axioms CentralTranslationComparison.tensor_action
#print axioms BalancedBifunctor.OuterActions.centralIso_balanced
#print axioms BalancedBifunctor.OuterActions.centralIso_right_action
#print axioms BalancedBifunctor.OuterActions.centralIso_left
#print axioms BalancedBifunctor.OuterActions.centralIso_tensor
#print axioms RelativeDeligneTensorProduct.ofPureComparisons
#print axioms BimoduleTensorProduct.exists_central_comparison
#print axioms BimoduleTensorProduct.centerEquivalence_isomorphic
#print axioms InvertibleBimoduleClass.IsProduct.centerAction_eq
#print axioms InvertibleBimoduleClass.IsMultiplicative.centerHom
