/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:32:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Adjunction

/-! # A right adjoint with a left inverse is monadic

The quasi-inverse on algebras is the given left inverse applied to the
underlying object. This proof works with unrelated morphism universes.
-/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
variable {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) {V : C ⥤ D} (e : 𝟭 D ≅ U ⋙ V)
local notation "K" => Monad.comparison a

def lift (X : C) : V.obj X ⟶ F.obj X :=
  V.map (a.unit.app X) ≫ e.inv.app (F.obj X)

theorem lift_natural {X Y : C} (f : X ⟶ Y) :
    V.map f ≫ lift a e Y = lift a e X ≫ F.map f := by
  unfold lift
  erw [← V.map_comp_assoc,← a.unit_naturality,V.map_comp,assoc,assoc,e.inv.naturality]
  rfl

theorem lift_counit (Y : D) :
    lift a e (U.obj Y) ≫ a.counit.app Y = e.inv.app Y := by
  unfold lift
  erw [assoc,← e.inv.naturality,CategoryTheory.Functor.comp_map,← V.map_comp_assoc,
    a.right_triangle_components,V.map_id,id_comp]
  rfl

variable (M : a.toMonad.Algebra)

def lower : F.obj M.A ⟶ V.obj M.A := e.hom.app _ ≫ V.map M.a

theorem lift_lower : lift a e M.A ≫ lower a e M = 𝟙 _ := by
  unfold lift lower
  erw [assoc,e.inv_hom_id_app_assoc,← V.map_comp,M.unit,V.map_id]

theorem lower_lift :
    lower a e M ≫ lift a e M.A =
      e.hom.app _ ≫ lift a e (U.obj (F.obj M.A)) ≫ F.map M.a := by
  rw [lower,assoc,lift_natural]

theorem balance :
    F.map M.a ≫ lower a e M = a.counit.app (F.obj M.A) ≫ lower a e M := by
  unfold lower
  erw [e.hom.naturality_assoc,e.hom.naturality_assoc,CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_map,← V.map_comp,← V.map_comp,M.assoc]
  rfl

def forward : M.A ⟶ U.obj (V.obj M.A) :=
  a.unit.app M.A ≫ U.map (lower a e M)

theorem action_forward : M.a ≫ forward a e M = U.map (lower a e M) := by
  unfold forward
  erw [← a.unit_naturality_assoc,← U.map_comp,balance,U.map_comp,
    ← assoc,a.right_triangle_components,id_comp]

theorem forward_action :
    U.map (F.map (forward a e M)) ≫ U.map (a.counit.app (V.obj M.A)) = U.map (lower a e M) := by
  unfold forward
  erw [← U.map_comp,F.map_comp,assoc,a.counit_naturality,← assoc,
    a.left_triangle_components,id_comp]

def objectIso : M ≅ (K).obj (V.obj M.A) :=
  Monad.Algebra.isoMk
    ⟨forward a e M,U.map (lift a e M.A) ≫ M.a,by
      unfold forward
      erw [assoc,← U.map_comp_assoc,lower_lift,U.map_comp,U.map_comp,assoc,assoc,
        ← M.assoc]
      change a.unit.app M.A ≫ U.map (e.hom.app _) ≫ U.map (lift a e _) ≫
        U.map (a.counit.app (F.obj M.A)) ≫ M.a = _
      erw [← U.map_comp_assoc (lift a e _),lift_counit,← U.map_comp_assoc,e.hom_inv_id_app,
        U.map_id,id_comp,M.unit],by
      erw [assoc,action_forward,← U.map_comp,lift_lower,U.map_id]
      rfl⟩
    ((forward_action a e M).trans (action_forward a e M).symm)

def algebraIso : 𝟭 a.toMonad.Algebra ≅ a.toMonad.forget ⋙ V ⋙ (K) :=
  NatIso.ofComponents (objectIso a e) (by
    intro X Y f
    apply Monad.Algebra.Hom.ext
    change f.f ≫ forward a e Y = forward a e X ≫ U.map (V.map f.f)
    unfold forward lower
    erw [← a.unit_naturality_assoc,assoc,← U.map_comp,← U.map_comp,
      e.hom.naturality_assoc,assoc,CategoryTheory.Functor.comp_map,
      ← V.map_comp,← V.map_comp,f.h])

def equivalence : D ≌ a.toMonad.Algebra :=
  CategoryTheory.Equivalence.mk (K) (a.toMonad.forget ⋙ V) e (algebraIso a e).symm

theorem monadic (e : 𝟭 D ≅ U ⋙ V) : (K).IsEquivalence :=
  (equivalence a e).isEquivalence_functor

end CatLib.Bimonad.Fibre
