/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:43:47 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Realization
public import CatLib.TensorCategory.Module.ActionEnd.Projection
public import CatLib.TensorCategory.Module.ActionEnd.Coend
public import CatLib.TensorCategory.Module.DualExactAction

/-! # Transport of the regular action to a category of bimodules -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {B : Type*} [Category* B] [Preadditive B] [Linear k B] [MonoidalCategory B]

theorem Realization.pull {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (e : D ≌ C) [e.functor.Linear k] [e.functor.Monoidal]
    (h : Realization k C B) : Realization k D B := by
  obtain ⟨T,t,a,l,r,x,y,i,n,⟨m⟩⟩ := h
  exact ⟨T,t,a,l,r,x,y,e.trans i,inferInstanceAs ((e.functor ⋙ i.functor).Linear k),
    ⟨inferInstanceAs (e.functor ⋙ i.functor).Monoidal⟩⟩

variable (C)
open ActionEnd CategoryTheory.Functor

theorem regular_action (E : RightExactLinearFunctor k C C ≌ B)
    [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal] :
    Realization k C B := by
  let : LinearModuleCategory C C k := regularLinearModuleCategory k
  let A := action k C C
  let R := (rightExactLinear k C C).ι ⋙ (evaluation C C).obj (𝟙_ C)
  let i : 𝟭 C ≅ A ⋙ R := NatIso.ofComponents (fun X => (ρ_ X).symm) (by
    intro X Y f
    exact rightUnitor_inv_naturality f)
  let j : 𝟭 C ≅ (A ⋙ E.functor) ⋙ E.inverse ⋙ R :=
    i ≪≫ isoWhiskerLeft A (isoWhiskerRight E.unitIso R)
  have : A.IsLeftAdjoint := (adj k C C).isLeftAdjoint
  have : A.IsRightAdjoint := action_rightAdjoint k C C
  exact realize k j

end CatLib.HopfAlgebroid
