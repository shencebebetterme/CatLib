/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:43:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Free
public import CatLib.CategoryTheory.Monoidal.Bimonad.AntiMultiplicative
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Hopf monads from monoidal adjunctions

Bruguières and Virelizier, Theorem 9.1 and Remark 9.3.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open Functor.LaxMonoidal Functor.Monoidal
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]

/-- Section 3.6. The bimonad admits both antipodes. -/
def Hopf [RigidCategory C] (T : Monad C) [IsBimonad T] :=
  Nonempty (LeftAntipode T) ∧ Nonempty (RightAntipode T)

theorem hopf_iff [RigidCategory C] (T : Monad C) [IsBimonad T] :
    Hopf T ↔ Nonempty (RigidCategory T.Algebra) := by
  rw [Hopf,LeftAntipode.iff_rigid,RightAntipode.iff_rigid]
  exact ⟨fun ⟨⟨p⟩,⟨q⟩⟩ => ⟨{toRightRigidCategory := p,toLeftRigidCategory := q}⟩,
    fun ⟨d⟩ => ⟨⟨d.toRightRigidCategory⟩,⟨d.toLeftRigidCategory⟩⟩⟩

theorem left_of_adjunction [RightRigidCategory C] (d : ∀ X, HasRightDual (F.obj X)) :
    Nonempty (LeftAntipode a.toMonad) := by
  apply (LeftAntipode.iff_free a.toMonad).mpr
  intro X
  let _ := d X
  let K := Monad.comparison a
  exact ⟨@HasRightDual.mk _ _ _ (K.obj (F.obj X)) (K.obj ((F.obj X)ᘁ))
    (mapExactPairing (Monad.comparison a) _ _)⟩

theorem right_of_adjunction [LeftRigidCategory C] (d : ∀ X, HasLeftDual (F.obj X)) :
    Nonempty (RightAntipode a.toMonad) := by
  apply (RightAntipode.iff_free a.toMonad).mpr
  intro X
  let _ := d X
  let K := Monad.comparison a
  exact ⟨@HasLeftDual.mk _ _ _ (K.obj (F.obj X)) (K.obj (ᘁ(F.obj X)))
    (mapExactPairing (Monad.comparison a) _ _)⟩

theorem hopf_of_adjunction [RigidCategory C] [RigidCategory D] :
    Hopf a.toMonad :=
  ⟨left_of_adjunction a (fun _ => inferInstance),right_of_adjunction a (fun _ => inferInstance)⟩

/-- Start with only the adjunction and the strong monoidal right adjoint. -/
theorem canonical {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal] (b : L ⊣ R)
    [RigidCategory C] [RigidCategory D] :
    letI := b.leftAdjointOplaxMonoidal
    Hopf b.toMonad := by
  let _ := b.leftAdjointOplaxMonoidal
  exact hopf_of_adjunction b

end CatLib.Bimonad
