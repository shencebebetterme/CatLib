/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:12:24 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneUniversal
public import CatLib.FusionCategory.Morita.InvertibleClasses
public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor
public import CatLib.TensorCategory.Module.BimoduleSections
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Restricting a module category over an enveloping Deligne product

A module over the product of C and the tensor reverse of D restricts
to a (C,D)-bimodule on its own underlying category. The two actions
are separately right exact and linear. Retaining the original product
action makes the comparison on the module category the identity.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open BimoduleCategory.Sections TensorCategory
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u v w
variable {k : Type*} [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal]

/-- The two section actions, with the original module as their underlying category. -/
abbrev sections (p : IsDeligneProduct k J)
    (N : Type u) [Category.{w} N] [Abelian N] [Linear k N]
    [FiniteAbelianCategory k N] [act : MonoidalLeftAction E N] [lin : LinearModuleCategory E N k]
    (s : ∀ n : N, IsFiniteSemisimple n) :
    FiniteSemisimpleBimoduleCategory.{u,w} k C D := by
  let := MultifusionCategory.reverseTensor k D
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Y : Dᴹᵒᵖ) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let F := J ⋙ curriedActionMop E N
  let := left F
  let := right F
  let := BimoduleCategory.Sections.bimodule F
  have byE (X : E) : CatLib.rightExactLinear k N N (actionLeft N X) :=
    ⟨(actionLeft_exact X).2,inferInstance⟩
  have atN (m : N) : CatLib.rightExactLinear k E N (actionRight E m) :=
    ⟨LinearModuleCategory.rightExact_right (k:=k) m,inferInstance⟩
  exact {
    carrier := N
    semisimple := s
    leftAt m := rightExactLinear_comp k N (p.rightExactBilinear.1 (𝟙_ Dᴹᵒᵖ)) (atN m)
    leftBy X := byE (J.obj (X,𝟙_ Dᴹᵒᵖ))
    rightAt m := rightExactLinear_comp k N (F := (unmopEquiv D).inverse)
      ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstanceAs ((mopFunctor D).Linear k)⟩
      (rightExactLinear_comp k N (p.rightExactBilinear.2 (𝟙_ C)) (atN m))
    rightBy Y := byE (J.obj (𝟙_ C,mop Y)) }

/-- Recover both actions while keeping the joint action and its comparison. -/
theorem exists_of_enveloping (p : IsDeligneProduct k J)
    (N : Type u) [Category.{w} N] [Abelian N] [Linear k N]
    [FiniteAbelianCategory k N] [act : MonoidalLeftAction E N] [lin : LinearModuleCategory E N k]
    (s : ∀ n : N, IsFiniteSemisimple n) :
    ∃ (M : FiniteSemisimpleBimoduleCategory.{u,w} k C D)
      (_ : MonoidalLeftAction E M.carrier) (_ : LinearModuleCategory E M.carrier k),
      Nonempty (ModuleEquivalence E N M.carrier) ∧
      Nonempty (PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M.carrier)
        (J ⋙ curriedActionMop E M.carrier)) := by
  let F := J ⋙ curriedActionMop E N
  exact ⟨sections p N s, act, lin,
    ⟨ModuleEquivalence.refl E N⟩,⟨presentation F⟩⟩

end CatLib.FiniteSemisimpleBimoduleCategory
