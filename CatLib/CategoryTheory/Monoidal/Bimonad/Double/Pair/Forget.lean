/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:29:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Action
public import CatLib.TensorCategory.ExactSequence.RightAdjoint

/-! # Forgetting the action preserves universal crossings -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T] {J : Type*} [Category* J]
    {A B : J ⥤ T.Algebra}
local notation "U" => T.forget
local notation "δ₀" => Functor.OplaxMonoidal.δ T.toFunctor
set_option maxHeartbeats 600000
variable [RigidCategory T.Algebra]
    {R : C ⥤ T.Algebra} (a : T.forget ⊣ R) {Y : C}

def lower (M L : T.Algebra) (Y : C) (f : L ⟶ M ⊗ R.obj Y) : L.A ⟶ M.A ⊗ Y :=
  f.f ≫ M.A ◁ a.counit.app Y

theorem lower_bijective (M L : T.Algebra) (Y : C) :
    Function.Bijective (lower a M L Y) := by
  let D := Mᘁ
  let : ExactPairing M D := inferInstanceAs (ExactPairing M (Mᘁ))
  let := Compatible.underlying M D
  let e := (tensorLeftHomEquiv L M D (R.obj Y)).symm.trans <|
    (a.homEquiv (D ⊗ L) Y).symm.trans (tensorLeftHomEquiv L.A M.A D.A Y)
  suffices lower a M L Y = e by rw [this]; exact e.bijective
  funext f
  apply (tensorLeftHomEquiv L.A M.A D.A Y).symm.injective
  dsimp only [e,Equiv.trans_apply,lower]
  erw [Equiv.symm_apply_apply,uncurry_post,a.homEquiv_counit]
  rfl

theorem lower_family :
    Function.Bijective (fun p : Family A B (R.obj Y) => (down p).post (a.counit.app Y)) := by
  constructor
  · intro p q e
    apply NatTrans.ext
    funext j
    apply (lower_bijective a (B.obj j) (A.obj j) Y).injective
    exact congrArg (fun z : Family (A ⋙ (U)) (B ⋙ (U)) Y => z.app j) e
  · intro q
    choose f h using fun j => (lower_bijective a (B.obj j) (A.obj j) Y).surjective (q.app j)
    have n (i j : J) (g : i ⟶ j) : A.map g ≫ f j = f i ≫ B.map g ▷ R.obj Y := by
      apply (lower_bijective a (B.obj j) (A.obj i) Y).injective
      have e : (A.map g).f ≫ q.app j = q.app i ≫ (B.map g).f ▷ Y := q.naturality g
      rw [← h i,← h j] at e
      change ((A.map g).f ≫ (f j).f) ≫ _ = ((f i).f ≫ (B.map g).f ▷ _) ≫ _
      rw [assoc,assoc,← whisker_exchange]
      exact e.trans (assoc _ _ _)
    refine ⟨⟨f,n⟩,?_⟩
    ext j
    exact h j

variable [RightRigidCategory C]

def forget (p : Universal A B) : Carrier A B where
  obj := p.obj.A
  part := down p.part
  bij N := by
    let b := (TensorFunctor.rightFromLeft T.adj).2
    have t := (lower_family (A := A) (B := B) (Y := N) b).comp
      ((p.bij _).comp (b.homEquiv p.obj N).bijective)
    suffices e : (down p.part).post (N := N) = fun f =>
        (down (p.part.post (b.homEquiv p.obj N f))).post (b.counit.app N) by rw [e]; exact t
    funext f
    ext j
    let g := b.homEquiv p.obj N f
    have w : g.f ≫ b.counit.app N = f := (b.homEquiv p.obj N).symm_apply_apply f
    change (p.part.app j).f ≫ (B.obj j).A ◁ f =
      ((p.part.app j).f ≫ (B.obj j).A ◁ g.f) ≫ (B.obj j).A ◁ b.counit.app N
    rw [assoc,← whiskerLeft_comp,w]

end Pair
end CatLib.HopfDouble
