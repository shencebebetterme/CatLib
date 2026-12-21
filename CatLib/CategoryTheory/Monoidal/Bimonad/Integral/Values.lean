/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:42:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Existence

/-! # Duality and the value functors of universal integrals -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

open Opposite
variable {C : Type*} [Category* C]


theorem ofNatural {T I : C ⥤ C} {Q : ∀ x : C, ∀ {Y : C}, (T.obj x ⟶ Y) → Prop}
    (s : ∀ x, Solution (Q x))
    (p : ∀ x, (s x).obj = I.obj x)
    (w : ∀ {x y} (f : x ⟶ y), T.map f ≫ (s y).arrow ≫ eqToHom (p y) =
      (s x).arrow ≫ eqToHom (p x) ≫ I.map f)
    (u : ∀ x, Epi (s x).arrow)
    (pre : ∀ {x y z : C} (f : x ⟶ y) (g : T.obj y ⟶ z), Q y g → Q x (T.map f ≫ g))
    (post : ∀ {x y z : C} (f : y ⟶ z) (g : T.obj x ⟶ y), Q x g → Q x (g ≫ f)) :
    ∃ v : T ⟶ I, Universal (fun {_} c => ∀ x, Q x (c.app x)) v := by
  let i := identify s pre I p w u
  let a := Solution.solution s pre
  have h := Solution.universal s pre
  refine ⟨a ≫ i.hom,fun x => post _ _ (h.1 x),?_⟩
  intro K c hc
  obtain ⟨d,e,z⟩ := h.2 c hc
  refine ⟨i.inv ≫ d,by dsimp only; rw [assoc,Iso.hom_inv_id_assoc]; exact e,fun g hg => ?_⟩
  apply (Iso.eq_inv_comp i).mpr
  exact z _ (by dsimp only; rw [← assoc]; exact hg)

variable [MonoidalCategory C] [RigidCategory C]

/-- The paper's postfix and prefix exclamation marks, respectively. -/
def postfixDual (K : C ⥤ C) := R C ⋙ K.op ⋙ (L C).leftOp
def prefixDual (K : C ⥤ C) := L C ⋙ K.op ⋙ (R C).leftOp

def valueR (W : C ≌ Cᵒᵖ) : C ≌ C := W.trans (rightEquiv C).symm
def valueL (W : C ≌ Cᵒᵖ) : C ≌ C := W.symm.rightOp.trans (leftEquiv C).symm

def inverseR (W : C ≌ Cᵒᵖ) : (valueR W).inverse ≅ postfixDual (valueL W).functor :=
  Functor.isoWhiskerLeft (R C ⋙ W.inverse) (rightEquiv C).unitIso

def inverseL (W : C ≌ Cᵒᵖ) : (valueL W).inverse ≅ prefixDual (valueR W).functor :=
  Functor.isoWhiskerLeft (L C ⋙ W.leftOp.functor) (leftEquiv C).unitIso

end CatLib.Bimonad.Integral
