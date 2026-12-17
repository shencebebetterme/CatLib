/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:17:39 +08:00
-/
import CatLib.CategoryTheory.Monoidal.ActionEquiv

/-! # Complete action and monoidal structure round trips (EGNO 7.1.3) -/

open CategoryTheory MonoidalCategory MonoidalOpposite CatLib
attribute [local instance] endofunctorMonoidalCategory

variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]

open MonoidalLeftAction in
example [a : MonoidalLeftAction C M] :
    actionOfMonoidalFunctorToEndofunctorMop (curriedActionMop C M) = a :=
  (monoidalLeftActionEquiv C M).left_inv a

open MonoidalLeftAction in
example (F : C ⥤ (M ⥤ M)ᴹᵒᵖ) [m : F.Monoidal] :
    letI := actionOfMonoidalFunctorToEndofunctorMop F
    (⟨curriedActionMop C M, curriedActionMopMonoidal C M⟩ :
      Σ G : C ⥤ (M ⥤ M)ᴹᵒᵖ, G.Monoidal) = ⟨F, m⟩ :=
  (monoidalLeftActionEquiv C M).right_inv ⟨F, m⟩

open MonoidalRightAction in
example [a : MonoidalRightAction C M] :
    actionOfMonoidalFunctorToEndofunctor (curriedAction C M) = a :=
  (monoidalRightActionEquiv C M).left_inv a

open MonoidalRightAction in
example (F : C ⥤ M ⥤ M) [m : F.Monoidal] :
    letI := actionOfMonoidalFunctorToEndofunctor F
    (⟨curriedAction C M, curriedActionMonoidal⟩ :
      Σ G : C ⥤ M ⥤ M, G.Monoidal) = ⟨F, m⟩ :=
  (monoidalRightActionEquiv C M).right_inv ⟨F, m⟩

#print axioms monoidalLeftActionEquiv
#print axioms monoidalRightActionEquiv
