/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.FiberFunctor

/-! # Normalized quasi-fiber functors and twists (§5.12) -/

@[expose] public section
namespace CatLib.QuasiFiberStructure

open CategoryTheory CategoryTheory.MonoidalCategory
universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] {F : C ⥤ ModuleCat.{u} k}

/-- The tensor comparison of `J` is the identity on either unit slot when the units
are identified using `J.unitIso` and the left and right unitors (§5.12.1). -/
def IsNormalized (J : QuasiFiberStructure k F) : Prop :=
  (∀ X : C, J.unitIso.hom ▷ F.obj X ≫ J.tensorIso.hom.app (𝟙_ C, X) ≫ F.map (λ_ X).hom =
    (λ_ (F.obj X)).hom) ∧
  ∀ X : C, F.obj X ◁ J.unitIso.hom ≫ J.tensorIso.hom.app (X, 𝟙_ C) ≫ F.map (ρ_ X).hom =
    (ρ_ (F.obj X)).hom

/-- The twist `J₁⁻¹J₂` in Definition 5.12.2 is a natural automorphism of the functor
`(X,Y) ↦ F(X) ⊗ F(Y)`. Its component first uses `J₂`, then the inverse comparison of `J₁`. -/
def twist (J₁ J₂ : QuasiFiberStructure k F) :
    F.prod F ⋙ tensor (ModuleCat k) ≅ F.prod F ⋙ tensor (ModuleCat k) :=
  J₂.tensorIso ≪≫ J₁.tensorIso.symm

/-- Applying the twist before `J₁` recovers the tensor comparison of `J₂`. -/
theorem twist_comp (J₁ J₂ : QuasiFiberStructure k F) :
    (J₁.twist J₂).hom ≫ J₁.tensorIso.hom = J₂.tensorIso.hom := by simp [twist]

end CatLib.QuasiFiberStructure
