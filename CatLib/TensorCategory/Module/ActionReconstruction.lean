/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:45:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction

/-! # Recovering the action from the monoidal evaluation functor -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]

/-- Reconstructing an action from its monoidal functor recovers even the
possibly nonstandard choice of action on pairs of morphisms. -/
theorem reconstruct (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
    [s : MonoidalLeftAction C M] :
    actionOfMonoidalFunctorToEndofunctorMop (curriedActionMop C M) = s := by
  rcases s with @⟨⟨obj,l,r,a,ass,unit⟩,h,_⟩
  have e : @a = fun {X Y m n} f g => l f m ≫ r Y g := by
    funext X Y m n f g
    exact h f g
  subst a
  rfl

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem monoidal_equal {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D)
    (s t : F.Monoidal)
    (u : s.ε = t.ε) (a : ∀ X Y, s.μ X Y = t.μ X Y) : s = t := by
  have h : s.η = t.η := by
    let := s
    apply (cancel_epi s.ε).mp
    rw [s.ε_η,u,t.ε_η]
  have g : ∀ X Y, s.δ X Y = t.δ X Y := by
    intro X Y
    let := s
    apply (cancel_epi (s.μ X Y)).mp
    rw [s.μ_δ,a,t.μ_δ]
  have a' := funext fun X => funext (a X)
  have g' := funext fun X => funext (g X)
  rcases s with @⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩
  rcases t with @⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩
  subst_vars
  rfl

end CatLib.RestrictAction
