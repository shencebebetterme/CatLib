/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:48:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Ribbon

/-! # Grouplike elements, convolution and the regular actions -/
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

open MonadAlgebras Element

omit [MonoidalCategory C] [IsBimonad T] in
section
variable (a b : Element T)

/-- Convolution, in the order of equation (5). -/
def star : Element T := flat (b.sharp ≫ a.sharp)

@[simp] theorem sharp_star : (star a b).sharp = b.sharp ≫ a.sharp :=
  sharp_flat _

theorem sharp_inj : Function.Injective (@sharp C _ T) := (correspondence T).injective

@[simp] theorem sharp_eta : sharp T.η = 𝟙 _ :=
  NatTrans.ext (funext fun M => M.unit)

theorem star_app (X : C) : (star a b).app X = b.app X ≫ a.app (T.obj X) ≫ T.μ.app X := by
  change T.η.app X ≫ b.sharp.app (T.free.obj X) ≫ _ = _
  rw [← assoc]
  change (flat b.sharp).app X ≫ _ = _
  rw [flat_sharp]
  rfl

theorem star_central (h : Central a) : star a b = star b a := by
  apply sharp_inj
  rw [sharp_star,sharp_star]
  ext M
  exact b.sharp.naturality ((lift a h).app M) |>.symm

end

variable (a : Element T)

def Grouplike : Prop :=
  (∀ X Y : C, a.app (X ⊗ Y) ≫ δ T.toFunctor X Y = a.app X ⊗ₘ a.app Y) ∧
  a.app (𝟙_ C) ≫ η T.toFunctor = 𝟙 _

theorem grouplike_iff : Grouplike a ↔
    (∀ M N : T.Algebra, a.sharp.app (M ⊗ N) = a.sharp.app M ⊗ₘ a.sharp.app N) ∧
    a.sharp.app (𝟙_ T.Algebra) = 𝟙 _ := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h M N
    change a.app (M.A ⊗ N.A) ≫ δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a) =
      (a.app M.A ≫ M.a) ⊗ₘ (a.app N.A ≫ N.a)
    rw [← assoc,h,tensorHom_comp_tensorHom]
  · intro h X Y
    have e := congrArg (fun f => (T.η.app X ⊗ₘ T.η.app Y) ≫ f) (h (T.free.obj X) (T.free.obj Y))
    erw [tensorHom_comp_tensorHom] at e
    change _ = (flat a.sharp).app X ⊗ₘ (flat a.sharp).app Y at e
    rw [flat_sharp] at e
    refine Eq.trans ?_ e
    change _ = _ ≫ a.app (T.obj X ⊗ T.obj Y) ≫ δ T.toFunctor (T.obj X) (T.obj Y) ≫
      (T.μ.app X ⊗ₘ T.μ.app Y)
    erw [a.naturality_assoc (T.η.app X ⊗ₘ T.η.app Y),← δ_natural_assoc,
      tensorHom_comp_tensorHom,T.right_unit,T.right_unit,id_tensorHom_id,comp_id]
    rfl

theorem monoidal_iff : Grouplike a ↔ NatTrans.IsMonoidal a.sharp := by
  rw [grouplike_iff]
  constructor
  · rintro ⟨h,t⟩
    constructor
    · exact (id_comp _).trans t
    · intro M N
      exact (id_comp _).trans ((h M N).trans (comp_id _).symm)
  · intro h
    refine ⟨fun M N => ?_,?_⟩
    · exact (id_comp _).symm.trans ((h.tensor M N).trans (comp_id _))
    · exact (id_comp _).symm.trans h.unit

end CatLib.Bimonad.Sovereign
