/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:41:29 +08:00
-/
module

public import CatLib.CategoryTheory.MonadLifting

/-! # Recovering a lifting cell from the actions on algebras -/

@[expose] public section
namespace CatLib.MonadAlgebras.Lifting
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
  {T : Monad C} {S : Monad D} {L : C ⥤ D}

structure Action (T : Monad C) (S : Monad D) (L : C ⥤ D) where
  act (M : T.Algebra) : S.obj (L.obj M.A) ⟶ L.obj M.A
  unit (M : T.Algebra) : S.η.app _ ≫ act M = 𝟙 _
  mul (M : T.Algebra) : S.μ.app _ ≫ act M = S.map (act M) ≫ act M
  natural {M N : T.Algebra} (f : M ⟶ N) :
    S.map (L.map f.f) ≫ act N = act M ≫ L.map f.f

namespace Action
variable (a : Action T S L)

def cell : L ⋙ S.toFunctor ⟶ T.toFunctor ⋙ L where
  app X := S.map (L.map (T.η.app X)) ≫ a.act (T.free.obj X)
  naturality X Y f := by
    have n : S.map (L.map (T.map f)) ≫ a.act (T.free.obj Y) =
      a.act (T.free.obj X) ≫ L.map (T.map f) := a.natural (T.free.map f)
    change S.map (L.map f) ≫ _ = _ ≫ L.map (T.map f)
    erw [assoc,← n,← S.map_comp_assoc,← L.map_comp,← S.map_comp_assoc,← L.map_comp,
      T.unit_naturality]

@[reassoc]
theorem recover (M : T.Algebra) : a.cell.app M.A ≫ L.map M.a = a.act M := by
  have n : S.map (L.map M.a) ≫ a.act M =
      a.act (T.free.obj M.A) ≫ L.map M.a := a.natural (M := T.free.obj M.A) (N := M) ⟨M.a,M.assoc.symm⟩
  erw [cell,assoc,← n,← S.map_comp_assoc,← L.map_comp,M.unit,L.map_id,S.map_id,id_comp]

def lifting : Lifting T S L where
  cell := a.cell
  unit X := by
    erw [cell,← S.unit_naturality_assoc,a.unit (T.free.obj X),comp_id]
  mul X := by
    have r : a.cell.app (T.obj X) ≫ L.map (T.μ.app X) = a.act (T.free.obj X) :=
      a.recover (T.free.obj X)
    rw [r]
    change _ ≫ S.map _ ≫ _ = S.map (_ ≫ _) ≫ _
    erw [← S.μ.naturality_assoc (L.map (T.η.app X)),S.map_comp,assoc,a.mul (T.free.obj X)]
    rfl

theorem unique (z : Lifting T S L)
    (h : ∀ M : T.Algebra, z.cell.app M.A ≫ L.map M.a = a.act M) : z = a.lifting := by
  apply Lifting.ext
  ext X
  change _ = S.map (L.map (T.η.app X)) ≫ a.act (T.free.obj X)
  erw [← h, z.natural_assoc,← L.map_comp,T.right_unit,L.map_id,comp_id]
  rfl

end Action
end CatLib.MonadAlgebras.Lifting
