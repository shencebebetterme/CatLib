/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:38:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Exchange

/-! # Lifting the centralizer through the forgetful functor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]
namespace Relative
variable (P : Relative T.forget) [RightRigidCategory C] [RigidCategory T.Algebra]

abbrev upstairs := P.lifting.functor

theorem upstairs_action (M : T.Algebra) : (P.upstairs.obj M).a =
    (P.omega M.A).hom ≫ P.map M.a := rfl

@[reassoc]
theorem part_linear (M N : T.Algebra) :
    P.image M.A N ≫ N.A ◁ (P.upstairs.obj M).a =
      (M ⊗ N).a ≫ (P M.A).part.app N := by
  have n : (P (T.obj M.A)).part.app N ≫ N.A ◁ P.map M.a =
      M.a ▷ N.A ≫ (P M.A).part.app N := P.natural _ N
  rw [P.upstairs_action,whiskerLeft_comp,P.omega_spec_assoc,n]
  change (Functor.OplaxMonoidal.δ T.toFunctor _ _ ≫ T.obj M.A ◁ N.a) ≫ _ ≫ _ =
    (Functor.OplaxMonoidal.δ T.toFunctor _ _ ≫ (M.a ⊗ₘ N.a)) ≫ _
  rw [tensorHom_def',assoc,assoc,assoc]

def upperPart (M : T.Algebra) :
    Family (tensorLeft M) (𝟭 T.Algebra) (P.upstairs.obj M) where
  app N :=
    { f := (P M.A).part.app N
      h := by
        change T.map _ ≫ Functor.OplaxMonoidal.δ T.toFunctor _ _ ≫
            (N.a ⊗ₘ (P.upstairs.obj M).a) = _
        rw [tensorHom_def,← assoc (Functor.OplaxMonoidal.δ _ _ _),← assoc]
        exact P.part_linear M N }
  naturality _ _ f := T.forget.map_injective ((P M.A).part.naturality f)

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
def down {M N : T.Algebra} (q : Family (tensorLeft M) (𝟭 T.Algebra) N) :
    Family (T.forget ⋙ tensorLeft M.A) T.forget N.A where
  app L := (q.app L).f
  naturality _ _ f := congrArg T.forget.map (q.naturality f)

def upperDesc {M N : T.Algebra} (q : Family (tensorLeft M) (𝟭 T.Algebra) N) :
    P.upstairs.obj M ⟶ N where
  f := (P M.A).desc (down q)
  h := by
    let f := (P M.A).desc (down q)
    apply P.image_ext (X := M.A)
    intro L
    have e : (P M.A).part.app L ≫ L.A ◁ f = (q.app L).f := (P M.A).fac _ L
    have n : T.map (L.A ◁ f) ≫ (rightOperator L N.A).f =
        (rightOperator L (P M.A).obj).f ≫ L.A ◁ T.map f := (rightLift T L).natural _
    change P.image M.A L ≫ L.A ◁ (T.map f ≫ N.a) =
      P.image M.A L ≫ L.A ◁ ((P.upstairs.obj M).a ≫ f)
    rw [whiskerLeft_comp,whiskerLeft_comp,P.part_linear_assoc,e,image,assoc,
      ← assoc (rightOperator L _).f,← n,assoc,← T.map_comp_assoc,e]
    have eq := (q.app L).h
    change T.map (q.app L).f ≫ (Functor.OplaxMonoidal.δ T.toFunctor _ _ ≫
       (L.a ⊗ₘ N.a)) = _ at eq
    rw [tensorHom_def] at eq
    exact (congrArg (T.map (q.app L).f ≫ ·) (assoc _ _ _)).trans eq

def lifted : Centralizer (𝟭 T.Algebra) := fun M =>
  { obj := P.upstairs.obj M
    part := P.upperPart M
    bij N := by
      constructor
      · intro f g h
        apply T.forget.map_injective
        apply (P M.A).hom_ext
        intro L
        exact congrArg (fun p : Family (tensorLeft M) (𝟭 T.Algebra) N => (p.app L).f) h
      · intro q
        refine ⟨P.upperDesc q,?_⟩
        ext L
        exact (P M.A).fac (down q) L }

end Relative
end CatLib.HopfDouble
