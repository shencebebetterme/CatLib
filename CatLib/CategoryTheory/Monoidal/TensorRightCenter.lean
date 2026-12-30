/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:56:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorRightComparison
public import CatLib.CategoryTheory.Monoidal.HalfBraiding

/-! # Central objects in the right regular representation

The half-braiding of X gives a natural transformation sliding its right
action across another right action. The two hexagons become ordinary
composition formulas. No coherence morphisms remain in these formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorRightComparison
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {F G H : C ⥤ C} {X Y Z : C}
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable (A : Center C) (u : F ≅ tensorRight A.1)
  (v : G ≅ tensorRight Y) (w : H ≅ tensorRight Z)

def slide : F ⋙ G ⟶ G ⋙ F := transport (prod u v) (prod v u) (A.2.β Y).hom

theorem slide_unit : slide A u (unit C) = 𝟙 _ := by
  rw [slide,HalfBraiding.β_unit_hom,← compose _ u,right_unit,left_unit_inv]
  exact Category.id_comp _

theorem unit_slide : slide (𝟙_ (Center C)) (unit C) v = 𝟙 _ := by
  change transport (prod (unit C) v) (prod v (unit C)) ((λ_ Y).hom ≫ (ρ_ Y).inv) = _
  rw [← compose _ v,left_unit,right_unit_inv]
  exact Category.id_comp _

theorem slide_naturality (f : Y ⟶ Z) :
    F ◁ₜ transport v w f ≫ slide A u w = slide A u v ≫ transport v w f ▷ₜ F := by
  rw [left v w u, right v w u, slide,slide,compose,compose,A.2.naturality]

theorem slide_right :
    slide A u (prod v w) = slide A u v ▷ₜ H ≫ G ◁ₜ slide A u w := by
  rw [slide,A.2.monoidal,← compose _ (prod (prod u v) w),← compose _ (prod (prod v u) w),
    ← compose _ (prod v (prod u w)),← compose _ (prod v (prod w u)),
    association_inv,association,association_inv,← right,← left]
  simp only [Category.id_comp,Category.comp_id]
  rfl

section
variable (B : Center C) (b : H ≅ tensorRight B.1)

theorem slide_morphism (f : A ⟶ B) :
    transport u b f.f ▷ₜ G ≫ slide B b v = slide A u v ≫ G ◁ₜ transport u b f.f := by
  rw [right u b v,left u b v,slide,slide,compose,compose,f.comm]

theorem slide_left :
    slide (A ⊗ B) (prod u b) v = F ◁ₜ slide B b v ≫ slide A u v ▷ₜ H := by
  change transport (prod (prod u b) v) (prod v (prod u b))
    ((α_ A.1 B.1 Y).hom ≫ A.1 ◁ (B.2.β Y).hom ≫ (α_ A.1 Y B.1).inv ≫
      (A.2.β Y).hom ▷ B.1 ≫ (α_ Y A.1 B.1).hom) = _
  rw [← compose _ (prod u (prod b v)),← compose _ (prod u (prod v b)),
    ← compose _ (prod (prod u v) b),← compose _ (prod (prod v u) b),
    association,association_inv,association,← left,← right]
  simp only [Category.id_comp,Category.comp_id]
  rfl

end

end CatLib.TensorRightComparison
