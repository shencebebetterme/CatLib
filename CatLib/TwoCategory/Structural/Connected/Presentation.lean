/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:30:07 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Separable
public import CatLib.TwoCategory.Pointed.Rep.Comparison
public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints

/-! # Classification of condensates by Morita classes

Two objects reached from the same base by condensation are equivalent
exactly when the two associated separable algebras in the loops admit
mutually inverse bimodules. Neither completeness nor connectedness is
needed for this comparison of objects already present.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Condensation
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Comparison.action
universe w v u t
variable {B : Type u} [Bicategory.{w,max v w} B] (k : Type t) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]
    {G X Y : B} (c : Condensation G X) (d : Condensation G Y)

include k c d in
/-- The local equivalence already detects equivalence of condensates. -/
theorem equivalent_iff_modules :
    Nonempty (Bicategory.Equivalence X Y) ↔
      Nonempty (ModuleEquivalence (EndMonoidal G) (G ⟶ X) (G ⟶ Y)) := by
  let M : Component G := ⟨X, ⟨c⟩⟩
  let N : Component G := ⟨Y, ⟨d⟩⟩
  have aux : Nonempty (Bicategory.Equivalence X Y) ↔
      Nonempty (Bicategory.Equivalence M N) :=
    ⟨Nonempty.map (Component.liftEquivalence (X := M) (Y := N)),
      Nonempty.map (mapEquivalence (Component.inclusion G).toPseudofunctor)⟩
  exact aux.trans ((equivalent_iff_of_local_equivalence (Component.comparison k G)
    (fun _ _ => inferInstance) M N).trans (ModCat.equivalent_iff _ _))

open MonoidalCategory Limits

local instance leftColimits (x : EndMonoidal G) :
    PreservesColimitsOfSize.{0,0} (tensorLeft x) := by
  let := endRigid G
  exact (tensorLeftAdjunction (ᘁx) x).leftAdjoint_preservesColimits

local instance rightColimits (x : EndMonoidal G) :
    PreservesColimitsOfSize.{0,0} (tensorRight x) := by
  let := endRigid G
  exact (tensorRightAdjunction x (xᘁ)).leftAdjoint_preservesColimits

include k
/-- Classification by Morita equivalence of the separable internal ends. -/
theorem equivalent_iff_morita :
    Nonempty (Bicategory.Equivalence X Y) ↔
      AlgebraMoritaEquivalent c.algebra d.algebra := by
  rw [algebraMoritaEquivalent_iff, equivalent_iff_modules k c d]
  exact ⟨Nonempty.map (fun e => ((c.presentation k).inverse.trans e).trans (d.presentation k)),
    Nonempty.map (fun e => ((c.presentation k).trans e).trans (d.presentation k).inverse)⟩

/-- Independence of the presenting condensation, witnessed by inverse bimodules. -/
theorem morita_of_same_target (e : Condensation G X) :
    AlgebraMoritaEquivalent c.algebra e.algebra :=
  (equivalent_iff_morita k c e).mp ⟨Bicategory.Equivalence.id X⟩

end CatLib.TwoCategory.Condensation
