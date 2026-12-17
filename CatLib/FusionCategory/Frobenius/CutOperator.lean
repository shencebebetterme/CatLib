/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:54:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EmptyBoundary

/-! # Operators on cuts and their morphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

structure Operator (X : C) where
  act : ∀ ⦃Y : C⦄, Family r Y → Family r (X ⊗ Y)
  map {Y Z : C} {P : Family r Y} {Q : Family r Z} {f : Y ⟶ Z} :
    P.Maps Q f → (act P).Maps (act Q) (X ◁ f)

namespace Operator
variable {r}

def Good (A : Operator r X) (B : Operator r Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃D : C⦄ (P : Family r D), (A.act P).Maps (B.act P) (f ▷ D)

variable {A : Operator r X} {B : Operator r Y} {F : Operator r Z}

theorem identity (A : Operator r X) : Good A A (𝟙 _) := by
  intro D P
  rw [id_whiskerRight]
  exact Family.maps_id _

theorem Good.comp {f g} (h : Good A B f) (l : Good B F g) : Good A F (f ≫ g) := by
  intro D P
  rw [comp_whiskerRight]
  exact Family.Maps.comp (h P) (l P)

theorem Good.scale {f} (h : Good A B f) {c : ℂ} (hc : IsIntegral ℤ c) :
    Good A B (c • f) := by
  intro D P U V a ha
  rw [MonoidalLinear.smul_whiskerRight,MonoidalLinear.smul_whiskerRight,Linear.comp_smul]
  exact (B.act P).scale hc (h P ha)

def change (A : Operator r X) (e : Y ≅ X) : Operator r Y where
  act ⦃_⦄ P := (A.act P).pull (e.hom ▷ _)
  map {D E P Q f} h := by
    intro U V u hu
    change (A.act Q).holds U V ((u ≫ (Y ◁ f) ▷ V.obj) ≫ (e.hom ▷ E) ▷ V.obj)
    rw [Category.assoc,← comp_whiskerRight,whisker_exchange,comp_whiskerRight,← Category.assoc]
    exact A.map h hu

def unit (r : RibbonStructure C) : Operator r (𝟙_ C) where
  act ⦃D⦄ P := P.pull (λ_ D).hom
  map {D E P Q f} h := by
    intro U V u hu
    change Q.holds U V ((u ≫ (𝟙_ C ◁ f) ▷ V.obj) ≫ (λ_ E).hom ▷ V.obj)
    rw [Category.assoc,← comp_whiskerRight,leftUnitor_naturality,comp_whiskerRight,← Category.assoc]
    exact h hu

def pair (A : Operator r X) (B : Operator r Y) : Operator r (X ⊗ Y) where
  act ⦃D⦄ P := (A.act (B.act P)).pull (α_ X Y D).hom
  map {D E P Q f} h := by
    intro U V u hu
    change (A.act (B.act Q)).holds U V ((u ≫ ((X ⊗ Y) ◁ f) ▷ V.obj) ≫
      (α_ X Y E).hom ▷ V.obj)
    rw [Category.assoc,← comp_whiskerRight,tensor_whiskerLeft_assoc,
      Iso.inv_hom_id,Category.comp_id,comp_whiskerRight,← Category.assoc]
    exact A.map (B.map h) hu

end Operator

end CatLib.Frobenius.Alexander
