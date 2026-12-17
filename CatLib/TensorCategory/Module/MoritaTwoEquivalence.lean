/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:14:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaEssentialImage

/-! # Categorical Morita duality (EGNO 7.12.16)

The assignment (7.36) acts by postcomposition on the Hom categories.
Its unit and composition comparisons are `moritaHomUnitIso` and
`moritaHomCompIso`. Naturality, the associativity diagram and the two unit
diagrams are proved in `MoritaCoherence`. Here we collect the two
equivalence criteria for this particular assignment.

A single universe for objects and morphisms makes the collection of
module categories closed under taking functor categories. The individual
results allow more general universe parameters.
-/

@[expose] public section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
universe u

variable (k : Type*) [Field k] {C M : Type u} [Category.{u} C] [FiniteMultitensorCategory k C]
    [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (exactM : IsExactModuleAction C M) (faithful : IsFaithfulModuleCategory C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ

include faithful in
/-- EGNO 7.12.16. The images are finite exact modules, every functor on
Hom categories is an equivalence, and every target module is equivalent
as a module category to an image. -/
theorem moritaTwoEquivalence :
    letI := reverseFiniteMultitensorOfExact k exactM
    (∀ (N : Type u) [Category.{u} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
      [LinearModuleCategory C N k] [FiniteAbelianCategory k N], IsExactModuleAction C N →
        letI := RightExactModuleFunctor.abelian k C M N
        let S := RightExactModuleFunctor C M N k
        FiniteAbelianCategory k S ∧ LinearModuleCategory D S k ∧ IsExactModuleAction D S) ∧
    (∀ (N P : Type u) [Category.{u} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
      [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
      [Category.{u} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
      [LinearModuleCategory C P k] [FiniteAbelianCategory k P]
      (hN : IsExactModuleAction C N) (hP : IsExactModuleAction C P),
        (moritaHom k M hN hP).IsEquivalence) ∧
    (∀ (R : Type u) [Category.{u} R] [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
      [MonoidalLeftAction D R] [LinearModuleCategory D R k], IsExactModuleAction D R →
      ∃ (N : Type u) (_ : Category.{u} N) (_ : Abelian N) (_ : Linear k N)
        (_ : MonoidalLeftAction C N), FiniteAbelianCategory k N ∧ LinearModuleCategory C N k ∧
        IsExactModuleAction C N ∧ Nonempty (ModuleEquivalence D R (RightExactModuleFunctor C M N k))) := by
  let := reverseFiniteMultitensorOfExact k exactM
  refine ⟨?_, ?_, ?_⟩
  · intros
    exact moritaImage k exactM ‹_›
  · intros
    exact moritaHom_isEquivalence k M exactM _ _ faithful
  · intro R _ _ _ _ _ hR exactR
    exact moritaEssentiallySurjective k exactM faithful R hR exactR

end CatLib.DualModuleCategory
