/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:22:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadInverse

/-! # Functoriality of cross products in the upper monad -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {T : Monad C} {Q Q' : Monad T.Algebra} (j : Q ⟶ Q')
local notation "Z" => Monad.algebraFunctorOfMonadHom j
local notation "BA" => T.adj.comp Q.adj
local notation "AA" => T.adj.comp Q'.adj

def productTriangle :
    Q'.forget ⋙ T.forget ≅ (Z) ⋙ Q.forget ⋙ T.forget := Iso.refl _

def productMap : product T Q ⟶ product T Q' :=
  monadMap (AA) (BA) (Z) (productTriangle j)

def liftFree (M : T.Algebra) : Q.free.obj M ⟶ (Z).obj (Q'.free.obj M) where
  f := j.app M
  h := by
    change Q.map (j.app M) ≫ j.app _ ≫ Q'.μ.app M = Q.μ.app M ≫ j.app M
    rw [j.app_μ,assoc]

theorem productMate (X : C) :
    mate (AA) (BA) (Z) (productTriangle j) X = liftFree j (T.free.obj X) := by
  apply ((BA).homEquiv _ _).injective
  erw [mate,Equiv.apply_symm_apply,CategoryTheory.Adjunction.homEquiv_unit,
    CategoryTheory.Adjunction.comp_unit_app,CategoryTheory.Adjunction.comp_unit_app,
    Monad.adj_unit Q,Monad.adj_unit Q']
  change (T.adj.unit.app X ≫ T.forget.map (Q'.η.app _)) ≫ 𝟙 _ =
    (T.adj.unit.app X ≫ T.forget.map (Q.η.app _)) ≫ T.forget.map (j.app (T.free.obj X))
  erw [comp_id,assoc (T.adj.unit.app X) (T.forget.map (Q.η.app (T.free.obj X))),
    ← T.forget.map_comp,j.app_η]
  rfl

theorem productMap_app (X : C) :
    (productMap j).app X = (j.app (T.free.obj X)).f := by
  change (Q.forget ⋙ T.forget).map (mate (AA) (BA) (Z) (productTriangle j) X) ≫ 𝟙 _ = _
  erw [productMate,comp_id]
  rfl

variable [MonoidalCategory C] [IsBimonad T] [IsBimonad Q] [IsBimonad Q']
open MonoidalCategory

theorem productMap_bimonad (h : IsBimonadHom j) : IsBimonadHom (productMap j) := by
  let := restrictMonoidal h
  have : (productTriangle j).hom.IsMonoidal := by
    constructor
    · change (𝟙 (𝟙_ C) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
    · intro X Y
      change (𝟙 (X.A.A ⊗ Y.A.A) ≫ 𝟙 _) ≫ 𝟙 _ =
        (𝟙 X.A.A ⊗ₘ 𝟙 Y.A.A) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
  exact bimonadMap (AA) (BA) (Z) (productTriangle j)

end CatLib.Bimonad.Cross
