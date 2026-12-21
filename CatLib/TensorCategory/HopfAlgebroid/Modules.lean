/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:51:48 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.BaseMaps

/-! # The finite module presentation over the two base actions -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
open CategoryTheory.Functor
variable (k R A : Type u) [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]

variable [FiniteDimensional k R] [IsNoetherianRing R]
    [MonoidalCategory (FGModuleCat.{u} A)]

def HasHopfMonad (p : Presentation k R A) [p.U.Monoidal] : Prop :=
  ∃ (T : Monad (FiniteBimodule k R)) (_ : IsBimonad T) (_ : T.toFunctor.Additive)
    (_ : T.toFunctor.Linear k), T.toFunctor.IsLeftAdjoint ∧
    LeftFusionInvertible T ∧ RightFusionInvertible T ∧ Induced k R A T p

variable (C : Type v) [Category.{u} C] [FiniteTensorCategory k C]

/-- The Hopf monad is induced by restriction along the two commuting
maps of the base into a finite-dimensional algebra. -/
theorem modules :
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R) (_ : FiniteDimensional k R)
      (_ : IsNoetherianRing R)
      (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (_ : MonoidalCategory (FGModuleCat.{u} A)) (p : Presentation k R A) (_ : p.U.Monoidal),
      HasHopfMonad k R A p ∧
      ∃ E : C ≌ FGModuleCat.{u} A, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨B,b,c,d,n,T,t,m,l,r,x,y,e,h,⟨u⟩⟩ := finite k C
  obtain ⟨D,g,j,f,q,p,s,i,w⟩ := presentation e
  exact ⟨B,b,c,d,n,D,g,j,f,q,p,s,⟨T,t,m,l,r,x,y,i⟩,w⟩

end CatLib.HopfAlgebroid
