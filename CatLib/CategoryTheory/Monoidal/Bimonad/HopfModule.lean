/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:50:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.FreeCoaction

/-! # Right Hopf modules for bimonads -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

local notation "B" => T.free.obj (𝟙_ C)
local notation "K" => T.obj (𝟙_ C)

def trivial (T : Monad C) (X : C) : X ⟶ X ⊗ T.obj (𝟙_ C) :=
  (ρ_ X).inv ≫ X ◁ T.η.app (𝟙_ C)

@[reassoc]
theorem trivial_natural (T : Monad C) {X Y : C} (f : X ⟶ Y) :
    f ≫ trivial T Y = trivial T X ≫ f ▷ T.obj (𝟙_ C) := by
  unfold trivial
  rw [rightUnitor_inv_naturality_assoc,Category.assoc,whisker_exchange]

def coaction (T : Monad C) [IsBimonad T] (X : C) :
    T.free.obj X ⟶ T.free.obj X ⊗ T.free.obj (𝟙_ C) :=
  T.free.map (ρ_ X).inv ≫ δ T.free X (𝟙_ C)

@[reassoc]
theorem coaction_unit (T : Monad C) [IsBimonad T] (X : C) :
    T.η.app X ≫ (coaction T X).f = trivial T X ≫ T.η.app X ▷ T.obj (𝟙_ C) := by
  change T.η.app X ≫ T.map (ρ_ X).inv ≫ δ T.toFunctor X (𝟙_ C) = _
  rw [← Category.assoc,← T.unit_naturality C (ρ_ X).inv,Category.assoc,IsBimonad.unit_tensor,trivial,Category.assoc,← tensorHom_def']

theorem trivial_coassoc (X : C) :
    trivial T X ≫ X ◁ (coaction T (𝟙_ C)).f =
    trivial T X ≫ trivial T (X ⊗ K) ≫ (α_ X K K).hom := by
  conv_lhs =>
    rw [trivial,Category.assoc,← whiskerLeft_comp,coaction_unit,whiskerLeft_comp]
  rw [show trivial T (X ⊗ K) = (ρ_ _).inv ≫ _ ◁ T.η.app (𝟙_ C) from rfl,
    rightUnitor_tensor_inv,Category.assoc,Category.assoc,← associator_inv_naturality_right_assoc,
    Iso.inv_hom_id,Category.comp_id,← whiskerLeft_comp,← trivial_natural]
  unfold trivial
  simp only [whiskerLeft_comp,Category.assoc]

@[reassoc]
theorem projection_delta (M : T.Algebra) :
    projection M ≫ M ◁ coaction T (𝟙_ C) =
      T.free.map (trivial T M.A) ≫ projection (M ⊗ B) ≫ (α_ M B B).hom := by
  apply free_ext
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,Monad.Algebra.comp_f,
    unit_projection_assoc,← Category.assoc (T.η.app _) (T.free.map _).f,
    unit_free_map,Category.assoc]
  erw [unit_projection_assoc (M ⊗ B)]
  simpa only [trivial,Category.assoc] using! trivial_coassoc (T := T) M.A

structure RightModule (T : Monad C) [IsBimonad T] where
  obj : T.Algebra
  ρ : obj ⟶ obj ⊗ T.free.obj (𝟙_ C)
  counit : ρ ≫ obj ◁ η T.free ≫ (ρ_ obj).hom = 𝟙 _
  coassoc : ρ ≫ obj ◁ coaction T (𝟙_ C) =
    ρ ≫ ρ ▷ T.free.obj (𝟙_ C) ≫ (α_ _ _ _).hom

theorem coaction_projection (X : C) :
    coaction T X = T.free.map (T.η.app X) ≫ projection (T.free.obj X) := by
  apply free_ext
  rw [coaction_unit,Monad.Algebra.comp_f,← Category.assoc (T.η.app _),
    unit_free_map,Category.assoc]
  erw [unit_projection (T.free.obj X)]
  exact (trivial_natural T (T.η.app X)).symm

theorem coaction_counit (X : C) :
    coaction T X ≫ T.free.obj X ◁ η T.free ≫ (ρ_ _).hom = 𝟙 _ := by
  rw [coaction_projection,Category.assoc,projection_counit]
  apply T.forget.map_injective
  exact T.right_unit X

theorem coaction_coassoc (X : C) :
    coaction T X ≫ T.free.obj X ◁ coaction T (𝟙_ C) =
      coaction T X ≫ coaction T X ▷ B ≫ (α_ _ _ _).hom := by
  conv_lhs => rw [coaction_projection,Category.assoc,projection_delta,← Functor.map_comp_assoc]
  erw [trivial_natural T (T.η.app X)]
  conv_rhs =>
    lhs
    rw [coaction_projection]
  rw [Category.assoc,← projection_natural_assoc,← Functor.map_comp_assoc,coaction_unit]
  rfl

namespace RightModule

@[ext]
structure Hom (M N : RightModule T) where
  map : M.obj ⟶ N.obj
  colinear : map ≫ N.ρ = M.ρ ≫ map ▷ B

attribute [reassoc] Hom.colinear

instance : Category (RightModule T) where
  Hom := Hom
  id M := ⟨𝟙 _,by simp⟩
  comp f g := ⟨f.map ≫ g.map,by rw [Category.assoc,g.colinear,← Category.assoc,
    f.colinear,Category.assoc,comp_whiskerRight]⟩
  id_comp f := by apply Hom.ext; exact Category.id_comp _
  comp_id f := by apply Hom.ext; exact Category.comp_id _
  assoc f g h := by apply Hom.ext; exact Category.assoc _ _ _

variable {M N : RightModule T}

@[ext] theorem ext (f g : M ⟶ N) (h : f.map = g.map) : f = g := Hom.ext h

def forget (T : Monad C) [IsBimonad T] : RightModule T ⥤ T.Algebra where
  obj M := M.obj
  map f := f.map

instance : (forget T).Faithful where
  map_injective h := Hom.ext h

instance : (forget T).ReflectsIsomorphisms where
  reflects {M N} f e := by
    let _ : IsIso f.map := e
    have t : inv f.map ≫ M.ρ = N.ρ ≫ inv f.map ▷ B := by
      apply (cancel_epi f.map).mp
      rw [IsIso.hom_inv_id_assoc,← Category.assoc,f.colinear,Category.assoc,
        ← comp_whiskerRight,IsIso.hom_inv_id,id_whiskerRight,Category.comp_id]
    exact ⟨⟨⟨inv f.map,t⟩,Hom.ext (IsIso.hom_inv_id _),Hom.ext (IsIso.inv_hom_id _)⟩⟩

def free (T : Monad C) [IsBimonad T] : C ⥤ RightModule T where
  obj X := ⟨T.free.obj X,coaction T X,coaction_counit X,coaction_coassoc X⟩
  map {X Y} f := ⟨T.free.map f,by
    change T.free.map f ≫ coaction T Y = coaction T X ≫ T.free.map f ▷ T.free.obj (𝟙_ C)
    rw [coaction_projection,coaction_projection,Category.assoc,← projection_natural,
      ← Functor.map_comp_assoc,← Functor.map_comp_assoc,T.unit_naturality]
    rfl⟩
  map_id X := Hom.ext (T.free.map_id X)
  map_comp f g := Hom.ext (T.free.map_comp f g)

end RightModule
end CatLib.Bimonad
