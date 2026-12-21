/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:04:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Projection

/-! # The crossing of the induced coalgebra -/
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
local notation "e" => counit a

theorem u_iso (h : ∀ X, IsIso (Adjunction.left a (𝟙_ C) X)) (X : D) :
    IsIso (u a X) := by
  change IsIso ((F.map (λ_ (U.obj X)).inv ≫ δ F _ _) ≫ _)
  rw [assoc]
  exact inferInstanceAs (IsIso (F.map (λ_ (U.obj X)).inv ≫ Adjunction.left a (𝟙_ C) X))

theorem v_iso (h : ∀ X, IsIso (Adjunction.right a X (𝟙_ C))) (X : D) :
    IsIso (v a X) := by
  change IsIso ((F.map (ρ_ (U.obj X)).inv ≫ δ F _ _) ≫ _)
  rw [assoc]
  exact inferInstanceAs (IsIso (F.map (ρ_ (U.obj X)).inv ≫ Adjunction.right a X (𝟙_ C)))

variable [∀ X, IsIso (u a X)]

def s (X : D) : H ⊗ X ⟶ X ⊗ H := inv (u a X) ≫ v a X

@[reassoc] theorem slide (X : D) : u a X ≫ s a X = v a X := IsIso.hom_inv_id_assoc _ _

theorem s_nat {X Y : D} (f : X ⟶ Y) : H ◁ f ≫ s a Y = s a X ≫ f ▷ H := by
  rw [← cancel_epi (u a X),← assoc,← u_nat,assoc,slide,v_nat,slide_assoc]

theorem s_free (X : C) : l F X ≫ s a (F.obj X) = r F X := by
  rw [← u_free a,assoc,slide,v_free]

theorem cocommutative : d ≫ s a H = d :=
  (s_free a (𝟙_ C)).trans (at_unit F)

theorem s_counit (X : D) :
    s a X ≫ X ◁ η F = η F ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← cancel_epi (u a X),slide_assoc,v_counit,u_counit_assoc,
    Iso.inv_hom_id_assoc]

theorem s_comul (X : D) :
    s a X ≫ X ◁ d = d ▷ X ≫ (α_ H H X).hom ≫ H ◁ s a X ≫ (α_ H X H).inv ≫
      s a X ▷ H ≫ (α_ X H H).hom := by
  rw [← cancel_epi (u a X),slide_assoc,← rv,← lu_assoc,← whiskerLeft_comp_assoc,slide,
    lv_assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,slide]

variable [U.Monoidal] [a.IsMonoidal]
omit [∀ X, IsIso (u a X)] in

theorem u_one : u a (𝟙_ D) = F.map (η U) ≫ (ρ_ H).inv := by
  rw [u,counit,counit_unit,whiskerLeft_comp,← l_nat_assoc,← at_unit,r,assoc,
    ← right_unitality]

omit [∀ X, IsIso (u a X)] in
theorem v_one : v a (𝟙_ D) = F.map (η U) ≫ (λ_ H).inv := by
  rw [v,counit,counit_unit,comp_whiskerRight,← r_nat_assoc,at_unit,l,assoc,
    ← left_unitality]

theorem s_one : s a (𝟙_ D) = (ρ_ H).hom ≫ (λ_ H).inv := by
  rw [← cancel_epi (u a (𝟙_ D)),slide,v_one,u_one,assoc,Iso.inv_hom_id_assoc]

end CatLib.Bimonad.Induced
