/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:00:41 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Braiding.Maximum

/-! # Closing a strand in an order bound -/
@[expose] public section
noncomputable section
open CategoryTheory Category MonoidalCategory
namespace CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
namespace Crossing
variable {V X Y : C} (c : HalfBraiding V)

variable {A B E : C} (u : 𝟙_ C ⟶ Y ⊗ E)

def start (A : C) : A ⟶ (A ⊗ Y) ⊗ E :=
  (ρ_ A).inv ≫ A ◁ u ≫ (α_ A Y E).inv

def bend (f : A ⊗ Y ⟶ B) := start u A ≫ f ▷ E

theorem start_square {d : ℝ} (t : u ≫ dagger u = (d : ℂ) • 𝟙 _) (A : C) :
    start u A ≫ dagger (start u A) = (d : ℂ) • 𝟙 A := by
  have h : dagger (α_ A Y E).inv = (α_ A Y E).hom := (associator_unitary _ _ _).symm
  have k : dagger (ρ_ A).inv = (ρ_ A).hom := (rightUnitor_unitary _).symm
  simp only [start,DaggerCategory.dagger_comp,k,h,dagger_whiskerLeft,Category.assoc,
    Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc]
  rw [t,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id,Linear.smul_comp,id_comp,
    Linear.comp_smul,Iso.inv_hom_id]

theorem close_bound {M d : ℝ} (t : u ≫ dagger u = (d : ℂ) • 𝟙 _)
    {f : A ⊗ Y ⟶ B} (h : Positive ((M : ℂ) • 𝟙 _ - f ≫ dagger f)) :
    Positive (((M * d : ℝ) : ℂ) • 𝟙 A - bend u f ≫ dagger (bend u f)) := by
  have b := (positive_whisker h E).sandwich (start u A)
  have r (v w : A ⊗ Y ⟶ A ⊗ Y) : (v - w) ▷ E = v ▷ E - w ▷ E :=
    (tensorRight E).map_sub
  rw [r,MonoidalLinear.smul_whiskerRight,id_whiskerRight,comp_whiskerRight,
    ← dagger_whiskerRight,Preadditive.sub_comp,Preadditive.comp_sub,
    Linear.smul_comp,id_comp,Linear.comp_smul,start_square u t,smul_smul] at b
  simp only [bend,Complex.ofReal_mul,DaggerCategory.dagger_comp,Category.assoc] at b ⊢
  exact b

theorem mixed {d : ℝ} (t : u ≫ dagger u = (d : ℂ) • 𝟙 _)
    (f : A ⊗ Y ≅ B) :
    bend u f.hom ≫ dagger (bend u (dagger f.inv)) = (d : ℂ) • 𝟙 A := by
  rw [bend,bend,DaggerCategory.dagger_comp,dagger_whiskerRight,DaggerCategory.dagger_dagger,
    Category.assoc,← comp_whiskerRight_assoc,f.hom_inv_id,id_whiskerRight,id_comp,
    start_square u t]

theorem tensor_bend (X : C) :
    bend u ((α_ V X Y).hom ≫ (c.β (X ⊗ Y)).hom) =
    (c.β X).hom ≫ X ◁ bend u (c.β Y).hom ≫ (α_ X (Y ⊗ V) E).inv ≫
      (α_ X Y V).inv ▷ E := by
  rw [c.monoidal,Iso.hom_inv_id_assoc]
  unfold bend start
  rw [comp_whiskerRight,← Category.assoc,Category.assoc (ρ_ _).inv,
    Category.assoc (_ ◁ u),← associator_inv_naturality_left,
    ← Category.assoc (_ ◁ u),whisker_exchange]
  monoidal

end Crossing

end CatLib.Unitary
