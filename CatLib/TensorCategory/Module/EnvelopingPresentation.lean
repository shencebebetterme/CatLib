/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:51:59 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneUniversal
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.TensorCategory.Module.BimodulePairEvaluation

/-! # Extending the commuting actions of a finite bimodule category

The ambient object universe of the module category is independent of
all Hom universes. The two actions and their interchange are recovered
on restriction to the factors of the enveloping Deligne product.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits TensorCategory
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096

universe z w
variable {k : Type*} [Field k] {C D E : Type*} [Category.{w} C] [Category.{w} D] [Category.{w} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
    (M : FiniteBimoduleCategory.{z,w} k C D) {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal] (p : IsDeligneProduct k J)

local notation "P" => M.carrier

include p in
/-- The joint action on the original module extends to any enveloping
Deligne product, with a monoidal comparison on the exterior pairs. -/
theorem exists_envelopingAction :
    ∃ (G : E ⥤ RightExactLinearFunctor k M.carrier M.carrier) (_ : G.Monoidal) (_ : G.Additive) (_ : G.Linear k)
      (e : J ⋙ G ≅ M.pureAction), e.hom.IsMonoidal :=
  TwoCategory.RTDefect.exists_monoidal_extension p
    (TwoCategory.RTDefect.IsBilinear.of_separate M.pureAction)

include p in
/-- A simultaneous presentation of the two actions over any enveloping
Deligne product, with their original interchange. -/
theorem exists_envelopingPresentation (ss : ∀ Z : E, IsFiniteSemisimple Z) :
    ∃ (_ : MonoidalLeftAction E P) (_ : LinearModuleCategory E P k),
      Nonempty (PairInterchange.Presentation (BimoduleCategory.pairInterchange C D P)
        (J ⋙ curriedActionMop E P)) := by
  obtain ⟨G, _, _, _, e, _⟩ := M.exists_envelopingAction p
  let (Z : E) : Projective Z := projective_of_semisimple ss _
  let : MonoidalLeftAction E P := RightExactLinearFunctor.action k G
  let : LinearModuleCategory E P k := RightExactLinearFunctor.linearModule_of_projective k G
  exact ⟨inferInstance, inferInstance, ⟨M.purePresentation J G e⟩⟩

end CatLib.FiniteBimoduleCategory
