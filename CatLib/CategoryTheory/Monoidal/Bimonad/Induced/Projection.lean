/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:03:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Coactions

/-! # The two projections from the comonad of an adjunction -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "G" => U ⋙ F
local notation "d" => l F (𝟙_ C)
def counit (X : D) : F.obj (U.obj X) ⟶ X := a.counit.app X
local notation "e" => counit a

omit [MonoidalCategory C] [MonoidalCategory D] [F.OplaxMonoidal] in
theorem natural {X Y : D} (f : X ⟶ Y) :
    F.map (U.map f) ≫ e Y = e X ≫ f := a.counit_naturality f

def u (X : D) : F.obj (U.obj X) ⟶ H ⊗ X := l F (U.obj X) ≫ H ◁ e X
def v (X : D) : F.obj (U.obj X) ⟶ X ⊗ H := r F (U.obj X) ≫ e X ▷ H

@[reassoc] theorem u_nat {X Y : D} (f : X ⟶ Y) :
    F.map (U.map f) ≫ u a Y = u a X ≫ H ◁ f := by
  rw [u,u,l_nat_assoc,← whiskerLeft_comp,natural,whiskerLeft_comp,assoc]

@[reassoc] theorem v_nat {X Y : D} (f : X ⟶ Y) :
    F.map (U.map f) ≫ v a Y = v a X ≫ f ▷ H := by
  rw [v,v,r_nat_assoc,← comp_whiskerRight,natural,comp_whiskerRight,assoc]

@[reassoc] theorem u_free (X : C) : F.map (a.unit.app X) ≫ u a (F.obj X) = l F X := by
  erw [u,l_nat_assoc,← whiskerLeft_comp,a.left_triangle_components,whiskerLeft_id,comp_id]
  rfl

@[reassoc] theorem v_free (X : C) : F.map (a.unit.app X) ≫ v a (F.obj X) = r F X := by
  erw [v,r_nat_assoc,← comp_whiskerRight,a.left_triangle_components,id_whiskerRight,comp_id]
  rfl

@[reassoc] theorem u_counit (X : D) : u a X ≫ η F ▷ X = e X ≫ (λ_ X).inv := by
  rw [u,assoc,whisker_exchange,l,assoc,← assoc (δ F _ _),← assoc,
    ← left_unitality,leftUnitor_inv_naturality]

@[reassoc] theorem v_counit (X : D) : v a X ≫ X ◁ η F = e X ≫ (ρ_ X).inv := by
  rw [v,assoc,← whisker_exchange,r,assoc,← assoc (δ F _ _),← assoc,
    ← right_unitality,rightUnitor_inv_naturality]

@[reassoc] theorem lu (X : D) :
    l F (U.obj X) ≫ H ◁ u a X = u a X ≫ d ▷ X ≫ (α_ _ _ _).hom := by
  rw [u,whiskerLeft_comp,ll_assoc,assoc,← associator_naturality_right,
    whisker_exchange_assoc]

@[reassoc] theorem rv (X : D) :
    r F (U.obj X) ≫ v a X ▷ H ≫ (α_ _ _ _).hom = v a X ≫ X ◁ d := by
  rw [v,comp_whiskerRight,assoc,associator_naturality_left,rr_assoc,assoc,whisker_exchange]

@[reassoc] theorem lv (X : D) :
    l F (U.obj X) ≫ H ◁ v a X =
      r F (U.obj X) ≫ u a X ▷ H ≫ (α_ _ _ _).hom := by
  rw [v,u,whiskerLeft_comp,lr_assoc,comp_whiskerRight,assoc,associator_naturality_middle]

/-- Both comultiplication equations in Lemma 6.5. -/
theorem comultiplications (X : D) :
    (a.toComonad.δ.app X ≫ u a (F.obj (U.obj X)) ≫ H ◁ u a X =
      u a X ≫ d ▷ X ≫ (α_ _ _ _).hom) ∧
    (a.toComonad.δ.app X ≫ v a (F.obj (U.obj X)) ≫ v a X ▷ H ≫ (α_ _ _ _).hom =
      v a X ≫ X ◁ d) := by
  change (F.map (a.unit.app (U.obj X)) ≫ _ = _) ∧ (F.map (a.unit.app (U.obj X)) ≫ _ = _)
  erw [u_free_assoc,v_free_assoc,lu,rv]
  exact ⟨rfl,rfl⟩

end CatLib.Bimonad.Induced
