/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:36:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Preferred

/-! # The tensor product of dual actions -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {T : Monad C} [IsBimonad T]

theorem compatible_unit (T : Monad C) [IsBimonad T] :
    @Compatible C _ _ T.toFunctor _ (𝟙_ C) (𝟙_ C) exactPairingUnit
      (η T.toFunctor) (η T.toFunctor) :=
  Compatible.ofPairing (𝟙_ T.Algebra) (𝟙_ T.Algebra)

theorem compatible_tensor (M N P Q : T.Algebra) [ExactPairing M.A N.A] [ExactPairing P.A Q.A]
    (h : Compatible T.toFunctor M.a N.a) (k : Compatible T.toFunctor P.a Q.a) :
    Compatible T.toFunctor (δ T.toFunctor M.A P.A ≫ (M.a ⊗ₘ P.a))
      (δ T.toFunctor Q.A N.A ≫ (Q.a ⊗ₘ N.a)) := by
  let _ := Compatible.lift M N h
  let _ := Compatible.lift P Q k
  exact Compatible.ofPairing (M ⊗ P) (Q ⊗ N)

end CatLib.Bimonad
