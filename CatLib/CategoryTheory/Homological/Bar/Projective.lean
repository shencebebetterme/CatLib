/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:50:15 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Contraction
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # Relative projectivity and allowable differentials of the bar resolution

These are the lifting and splitting conditions in §2.1 of
Faitg–Gainutdinov–Schweigert. They hold for an arbitrary adjunction
of preadditive categories with additive right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : C ⥤ C)

variable {D : Type*} [Category* D] {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U)

/-- The counit of an adjunction splits after applying its right adjoint. -/
def adjunctionSplitting : Splitting a.counit U where
  section_ := CategoryTheory.Functor.whiskerLeft U a.unit
  retract := a.right_triangle_components

/-- The comultiplication splits the counit after applying the comonad. -/
def comonadSplitting (T : Comonad C) : Splitting T.ε T.toFunctor where
  section_ := T.δ
  retract := T.right_counit

end CatLib.Bar

namespace CatLib
open CategoryTheory Category
variable {C D : Type*} [Category* C] [Category* D]

/-- Relative projectivity for the class of morphisms sent to split
epimorphisms by `U`. -/
def IsProjectiveRelativeTo (U : C ⥤ D) (X : C) : Prop :=
  ∀ ⦃P Q : C⦄ (j : P ⟶ Q) [IsSplitEpi (U.map j)] (f : X ⟶ Q), ∃ g, g ≫ j = f

/-- An allowable map has a generalized inverse after applying `U`. -/
def Allowable (U : C ⥤ D) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ s : U.obj Y ⟶ U.obj X, U.map f ≫ s ≫ U.map f = U.map f

end CatLib

namespace CatLib.Bar
open CategoryTheory Category Limits

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U)
include a

theorem projective_free (X : D) : IsProjectiveRelativeTo U (L.obj X) := by
  intro P Q j hj f
  refine ⟨(a.homEquiv X P).symm (a.homEquiv X Q f ≫ section_ (U.map j)), ?_⟩
  rw [← a.homEquiv_naturality_right_symm, assoc, IsSplitEpi.id, comp_id, Equiv.symm_apply_apply]

theorem projective_term (n : ℕ) (X : C) :
    IsProjectiveRelativeTo U (term (U ⋙ L) (n+1) X) := by
  induction n generalizing X with
  | zero => exact projective_free a (U.obj X)
  | succ n ih => exact ih (L.obj (U.obj X))

variable [Preadditive C] [Preadditive D] [U.Additive]

omit a in
theorem Splitting.allowable {G : C ⥤ C} {ε : G ⟶ 𝟭 C} (s : Splitting ε U)
    (n : ℕ) (X : C) : Allowable U (d ε n X) := by
  refine ⟨s.h n X, ?_⟩
  cases n with
  | zero => rw [s.start]; exact comp_id _
  | succ n =>
    have e := U.map (d ε (n+1) X) ≫= s.contract n X
    rw [Preadditive.comp_add, ← assoc _ (U.map _), ← U.map_comp, d_comp_d, U.map_zero,
      zero_comp, add_zero, comp_id] at e
    exact e

/-- Every bar differential is allowable, including the augmentation. -/
theorem allowable (n : ℕ) (X : C) : Allowable U (d a.counit n X) :=
  (adjunctionSplitting a).allowable n X

end CatLib.Bar
