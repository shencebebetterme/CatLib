/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:16:01 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.Whitehead
public import CatLib.TwoCategory.Linear

/-! # Local equivalences for Whitehead inverses

Between each pair of objects, the chosen inverse functor on hom categories
is precomposition with one equivalence followed by a quasi-inverse to
the local comparison at the target. This also proves local linearity over
the original scalars, independently of all object choices.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Pseudofunctor.Whitehead
open Bicategory CatLib.TwoCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {A B : Type*} [Bicategory A] [Bicategory B]
  (F : A ⥤ᵖ B) [∀ a a', (F.mapFunctor a a').IsEquivalence]
  (g : B → A) (e : ∀ b, Bicategory.Equivalence (F.obj (g b)) b)

theorem inverse_mapFunctor (b b' : B) :
    (inverse F g e).mapFunctor b b' =
      precomp b' (e b).hom ⋙ (toBase F g e (g b) b').asEquivalence.inverse := rfl

instance inverse_isEquivalence (b b' : B) :
    ((inverse F g e).mapFunctor b b').IsEquivalence := by
  rw [inverse_mapFunctor]
  let : (precomp b' (e b).hom).IsEquivalence :=
    (precompInvEquivalence (e b) b').isEquivalence_inverse
  infer_instance

/-- The constructed inverse is a biequivalence in its own right. -/
theorem inverse_isBiequivalence : IsBiequivalence (inverse F g e) where
  onHom b b' := inverse_isEquivalence F g e b b'
  onObjects a := by
    obtain ⟨f,⟨u⟩,⟨v⟩⟩ := isEquivalence_unitApp F g e a
    exact ⟨F.obj a,⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v⟩⟩

variable [∀ X Y : A, Preadditive (X ⟶ Y)] [∀ X Y : B, Preadditive (X ⟶ Y)]

instance inverse_additive [LocallyAdditive B] [∀ a a', (F.mapFunctor a a').Additive]
    (b b' : B) :
    ((inverse F g e).mapFunctor b b').Additive := by
  rw [inverse_mapFunctor]
  let : (toBase F g e (g b) b').asEquivalence.functor.Additive :=
    inferInstanceAs (F.mapFunctor (g b) (g b') ⋙ postcomp _ (e b').hom).Additive
  infer_instance

variable (k : Type*) [Semiring k]
  [∀ X Y : A, Linear k (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyLinear k B] [∀ a a', (F.mapFunctor a a').Linear k]

instance inverse_linear (b b' : B) :
    ((inverse F g e).mapFunctor b b').Linear k := by
  rw [inverse_mapFunctor]
  let : (toBase F g e (g b) b').asEquivalence.functor.Linear k :=
    inferInstanceAs (Functor.Linear k (F.mapFunctor (g b) (g b') ⋙ postcomp _ (e b').hom))
  infer_instance

end CategoryTheory.Pseudofunctor.Whitehead
