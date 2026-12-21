/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:57:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Involutory

/-! # Inner automorphisms and the square on elements -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

variable (a b : Element T)

omit [RigidCategory C] [MonoidalCategory C] [IsBimonad T] in
theorem right_cancel (h : Inverse b a) (X : C) :
    (T.map (a.app X) ≫ T.μ.app X) ≫ T.map (b.app X) ≫ T.μ.app X = 𝟙 _ := by
  have w : a.app X ≫ T.map (b.app X) ≫ T.μ.app X = T.η.app X := by
    erw [← a.naturality_assoc (b.app X)]
    exact h X
  erw [assoc,← T.mu_naturality_assoc C (b.app X),← T.assoc,← T.map_comp_assoc (T.map (b.app X)),
    ← T.map_comp_assoc,w,T.right_unit]

/-- The equivalence between (49) and the condition in Lemma 7.5. -/
theorem adjoint_iff (h : Inverse a b) (t : Inverse b a) :
    Intertwines l r p a ↔ ∀ X,
      (square l r p).app X =
        (a.app (T.obj X) ≫ T.μ.app X) ≫ T.map (b.app X) ≫ T.μ.app X := by
  constructor
  · intro w X
    erw [w,assoc,right_cancel a b t,comp_id]
  · intro w X
    erw [w,assoc,right_cancel b a h,comp_id]

/-- Remark 7.4. -/
theorem square_element :
    antipode l r (antipode l r a) = a ≫ (square l r p).toNatTrans := by
  let := preferred l r
  apply sharp_inj
  ext M
  apply (cancel_mono (p.iso.hom.app M.A)).mp
  have w (e : M.A ⟶ M.A) : e ≫ p.iso.hom.app M.A =
      p.iso.hom.app M.A ≫ (eᘁ)ᘁ := p.iso.hom.naturality e
  change (antipode l r (antipode l r a)).sharp.app M ≫ p.iso.hom.app M.A =
    ((a.app M.A ≫ (square l r p).app M.A) ≫ M.a) ≫ _
  erw [w,mate,mate,assoc,assoc,action,← a.naturality_assoc (p.iso.hom.app M.A)]
  rfl

include p in
theorem bijective : Function.Bijective (antipode l r) := by
  constructor
  · intro a b h
    have t := congrArg (antipode l r) h
    rw [square_element l r p,square_element l r p] at t
    ext X
    apply (cancel_mono (squareIso l r p X).hom).mp
    exact NatTrans.congr_app t X
  · intro a
    refine ⟨antipode l r (a ≫ (inv (square l r p)).toNatTrans),?_⟩
    rw [square_element l r p]
    ext X
    change (a.app X ≫ (squareIso l r p X).inv) ≫ (squareIso l r p X).hom = _
    erw [assoc,Iso.inv_hom_id,comp_id]

end CatLib.Bimonad.Sovereign
