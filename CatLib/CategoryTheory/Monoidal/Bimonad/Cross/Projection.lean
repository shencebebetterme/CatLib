/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:27:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Section
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.ProductMap

/-! # Projection to the lower monad from an augmented cross product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory CategoryTheory.Adjunction
variable [MonoidalCategory C] {T : Monad C} [IsBimonad T] (e : Augmentation T)

def trivial : C ⥤ T.Algebra where
  obj := e.trivial
  map := e.map

def trivialCore : (trivial e).CoreMonoidal where
  εIso := e.unitIso.symm
  μIso X Y := (e.pair X Y).symm
  μIso_hom_natural_left g X := by
    apply Monad.Algebra.Hom.ext
    exact (comp_id (g ▷ X)).trans (id_comp _).symm
  μIso_hom_natural_right X g := by
    apply Monad.Algebra.Hom.ext
    exact (comp_id (X ◁ g)).trans (id_comp _).symm
  associativity X Y Z := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

instance : (trivial e).Monoidal := (trivialCore e).toMonoidal

variable {Q : Monad T.Algebra} [IsBimonad Q] (d : Augmentation Q)
local notation "BA" => T.adj.comp Q.adj

def trivialTriangle : T.forget ≅ trivial d ⋙ Q.forget ⋙ T.forget := Iso.refl _

def projection : product T Q ⟶ T :=
  monadMap T.adj (BA) (trivial d) (trivialTriangle d) ≫ (adjToMonadIso T).hom

theorem projection_bimonad : IsBimonadHom (projection d) := by
  have : (trivialTriangle d).hom.IsMonoidal := by
    constructor
    · change 𝟙 (𝟙_ C) ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
    · intro X Y
      change 𝟙 (X.A ⊗ Y.A) ≫ 𝟙 _ = (𝟙 X.A ⊗ₘ 𝟙 Y.A) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
  exact (bimonadMap T.adj (BA) (trivial d) (trivialTriangle d)).comp (roundTrip T)

def trivialFree (M : T.Algebra) : Q.free.obj M ⟶ (trivial d).obj M :=
  ⟨d.e.app M,(d.mul M).symm⟩

theorem trivialMate (X : C) :
    mate T.adj (BA) (trivial d) (trivialTriangle d) X = trivialFree d (T.free.obj X) := by
  apply ((BA).homEquiv _ _).injective
  erw [mate,Equiv.apply_symm_apply,CategoryTheory.Adjunction.homEquiv_unit,
    CategoryTheory.Adjunction.comp_unit_app,Monad.adj_unit Q]
  change T.adj.unit.app X ≫ 𝟙 _ =
    (T.adj.unit.app X ≫ T.forget.map (Q.η.app _)) ≫ T.forget.map (d.e.app (T.free.obj X))
  erw [assoc (T.adj.unit.app X) (T.forget.map (Q.η.app (T.free.obj X))),
    ← T.forget.map_comp,d.unit,T.forget.map_id]
  rfl

theorem projection_app (X : C) :
    (projection d).app X = (d.e.app (T.free.obj X)).f := by
  change ((Q.forget ⋙ T.forget).map (mate T.adj (BA) (trivial d) (trivialTriangle d) X) ≫ 𝟙 _) ≫
    𝟙 _ = _
  erw [trivialMate,comp_id,comp_id]
  rfl

theorem inclusion_projection : inclusion T Q ≫ projection d = 𝟙 T := by
  ext X
  change (inclusion T Q).app X ≫ (projection d).app X = 𝟙 _
  rw [projection_app,inclusion_app]
  exact congrArg Monad.Algebra.Hom.f (d.unit (T.free.obj X))

end CatLib.Bimonad.Cross
