/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:34:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Relative
public import CatLib.CategoryTheory.Monoidal.Bimonad.RightAdjoint
public import CatLib.CategoryTheory.Monoidal.Bimonad.Closed

/-! # Transferring universal families through a Hopf monad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]

variable {X Y : C}

theorem uncurry_post {A B : C} [ExactPairing A B] {Z : C} (f : X ⟶ A ⊗ Y) (g : Y ⟶ Z) :
    (tensorLeftHomEquiv X A B Z).symm (f ≫ A ◁ g) =
      (tensorLeftHomEquiv X A B Y).symm f ≫ g := by
  apply (tensorLeftHomEquiv X A B Z).injective
  rw [tensorLeftHomEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem transpose_operator (M D : T.Algebra) [ExactPairing M D] (f : X ⟶ M.A ⊗ Y) :
    letI := Compatible.underlying M D
    (rightOperator D X).f ≫ (tensorLeftHomEquiv (T.obj X) M.A D.A (T.obj Y)).symm
      (T.map f ≫ (rightOperator M Y).f) =
      T.map ((tensorLeftHomEquiv X M.A D.A Y).symm f) := by
  let := Compatible.underlying M D
  suffices e : rightOperator D X ≫ (tensorLeftHomEquiv (T.free.obj X) M D (T.free.obj Y)).symm
        (T.free.map f ≫ rightOperator M Y) =
      T.free.map ((tensorLeftHomEquiv X M.A D.A Y).symm f) from
    congrArg T.forget.map e
  apply free_ext
  change T.η.app _ ≫ (rightOperator D X).f ≫
      (tensorLeftHomEquiv (T.obj X) M.A D.A (T.obj Y)).symm (T.map f ≫ (rightOperator M Y).f) =
    T.η.app _ ≫ T.map _
  rw [← assoc,rightOperator_unit,← tensorLeftHomEquiv_symm_naturality,
    ← T.unit_naturality_assoc C f,rightOperator_unit,← T.unit_naturality]
  exact uncurry_post f (T.η.app Y)

variable [RigidCategory T.Algebra] {R : C ⥤ C} (a : T.toFunctor ⊣ R)

def transfer (M : T.Algebra) (Y : C) (f : X ⟶ M.A ⊗ R.obj Y) :
    T.obj X ⟶ M.A ⊗ Y :=
  T.map f ≫ (rightOperator M (R.obj Y)).f ≫ M.A ◁ a.counit.app Y

theorem transfer_bijective (M : T.Algebra) (X Y : C) :
    Function.Bijective (transfer (X := X) a M Y) := by
  let D := Mᘁ
  let : ExactPairing M D := inferInstanceAs (ExactPairing M (Mᘁ))
  let := Compatible.underlying M D
  have : IsIso (rightOperator D X) := rightOperator_iso D X
  have : IsIso (rightOperator D X).f := T.forget.map_isIso (rightOperator D X)
  let e := (tensorLeftHomEquiv X M.A D.A (R.obj Y)).symm.trans <|
    (a.homEquiv _ _).symm.trans <|
      (asIso (rightOperator D X).f).homFromEquiv.trans <|
        tensorLeftHomEquiv (T.obj X) M.A D.A Y
  suffices transfer (X := X) a M Y = e by rw [this]; exact e.bijective
  funext f
  apply (tensorLeftHomEquiv (T.obj X) M.A D.A Y).symm.injective
  dsimp only [e,Equiv.trans_apply]
  erw [Equiv.symm_apply_apply,transfer,← assoc]
  apply (cancel_epi (rightOperator D X).f).mp
  erw [uncurry_post,← assoc,transpose_operator M D f]
  change _ = (rightOperator D X).f ≫ inv (rightOperator D X).f ≫ _
  rw [IsIso.hom_inv_id_assoc]
  rfl

end CatLib.HopfDouble
