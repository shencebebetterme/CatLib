/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:50:15 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Coyoneda

/-! # The linear functor represented by the tensor unit

For a locally Hom-finite linear monoidal category, `X ↦ Hom(𝟙,X)` takes values
in finite-dimensional vector spaces. Its tensor comparison sends `f ⊗ g` to
`𝟙 ≅ 𝟙 ⊗ 𝟙 → X ⊗ Y`. This comparison respects any braiding on the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitHom
open CategoryTheory MonoidalCategory BraidedCategory Opposite
open scoped TensorProduct
universe v u
variable (k : Type v) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [∀ X : C, Module.Finite k (𝟙_ C ⟶ X)]
set_option backward.isDefEq.respectTransparency false

/-- The vector space of maps from the unit, acting by postcomposition `h ↦ h ≫ f`. -/
def functor : C ⥤ FGModuleCat.{v} k where
  obj X := FGModuleCat.of k (𝟙_ C ⟶ X)
  map f := FGModuleCat.ofHom (Linear.rightComp k (𝟙_ C) f)
  map_id X := by ext h; exact Category.comp_id h
  map_comp f g := by ext h; exact (Category.assoc h f g).symm

instance : (functor (C := C) k).Additive where
  map_add := by intro X Y f g; ext h; exact Preadditive.comp_add _ _ _ h f g

instance : (functor (C := C) k).Linear k where
  map_smul := by intro X Y f r; ext h; exact Linear.comp_smul _ _ _ h r f

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The comparison on pure tensors is `(f,g) ↦ λ⁻¹ ≫ (f ⊗ g)`. -/
def tensorator (X Y : C) : (functor k).obj X ⊗ (functor k).obj Y ⟶ (functor k).obj (X ⊗ Y) :=
  FGModuleCat.ofHom ((Linear.leftComp k _ (λ_ (𝟙_ C)).inv).comp
    (TensorProduct.lift (tensorHomLinear₂ k (𝟙_ C) X (𝟙_ C) Y)))

/-- Tensoring maps out of the unit makes `Hom(𝟙,−)` lax monoidal, with unit `r ↦ r id_𝟙`. -/
instance : (functor (C := C) k).LaxMonoidal := Functor.LaxMonoidal.ofTensorHom
  (ε := FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))))
  (μ := tensorator k)
  (μ_natural := by
    intro X Y X' Y' f g
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p q
    change (λ_ _).inv ≫ ((p ≫ f) ⊗ₘ (q ≫ g)) = ((λ_ _).inv ≫ (p ⊗ₘ q)) ≫ (f ⊗ₘ g)
    simp)
  (associativity := by
    intro X Y Z
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro p q r
    let T := coyoneda.obj (op (𝟙_ C))
    exact congrArg (fun t : (T.obj X ⊗ T.obj Y) ⊗ T.obj Z ⟶ T.obj (X ⊗ (Y ⊗ Z)) =>
      t ((p,q),r)) (Functor.LaxMonoidal.associativity T X Y Z))
  (left_unitality := by
    intro X
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r p
    change r • p = ((λ_ _).inv ≫ ((r • 𝟙 _) ⊗ₘ p)) ≫ (λ_ _).hom
    simp [tensorHom_def, Linear.smul_comp, Linear.comp_smul])
  (right_unitality := by
    intro X
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p r
    change r • p = ((λ_ _).inv ≫ (p ⊗ₘ (r • 𝟙 _))) ≫ (ρ_ _).hom
    simp [tensorHom_def, Linear.smul_comp, Linear.comp_smul, unitors_inv_equal])

instance [BraidedCategory C] : (functor (C := C) k).LaxBraided where
  braided X Y := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p q
    change ((λ_ _).inv ≫ (p ⊗ₘ q)) ≫ (β_ X Y).hom = (λ_ _).inv ≫ (q ⊗ₘ p)
    rw [Category.assoc, braiding_naturality, braiding_tensorUnit_left]
    rw [← unitors_inv_equal]
    simp

end CatLib.UnitHom
