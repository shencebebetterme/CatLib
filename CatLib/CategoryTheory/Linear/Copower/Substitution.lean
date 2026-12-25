/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:22:13 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.Universal

/-! # Substitution in a copower

The associator sends the injection at `v ⊗ₜ w` to the injection at
`w` followed by the one at `v`. Its inverse flattens the two injections.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}
namespace System
variable (p : System k C)

/-- Maps in both variables are determined on generators. -/
def map (a : V ⟶ W) (f : X ⟶ Y) : p.obj V X ⟶ p.obj W Y :=
  (p.universal V X).desc ((Linear.leftComp k _ f).comp ((p.ι W Y).comp a.hom))

@[reassoc, simp]
theorem ι_map (a : V ⟶ W) (f : X ⟶ Y) (v : V) :
    p.ι V X v ≫ p.map a f = f ≫ p.ι W Y (a v) :=
  (p.universal V X).fac _ v

theorem ext {f g : p.obj V X ⟶ Y} (h : ∀ v, p.ι V X v ≫ f = p.ι V X v ≫ g) :
    f = g :=
  (p.universal V X).hom_ext h

theorem ext_tensor {f g : p.obj (V ⊗ W) X ⟶ Y}
    (h : ∀ v : V, ∀ w : W, p.ι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ f =
      p.ι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ g) : f = g := by
  apply p.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul v w => exact h v w
  | add x y hx hy => rw [map_add, Preadditive.add_comp, Preadditive.add_comp, hx, hy]

theorem ext_nested {f g : p.obj V (p.obj W X) ⟶ Y}
    (h : ∀ v : V, ∀ w : W, p.ι W X w ≫ p.ι V (p.obj W X) v ≫ f =
      p.ι W X w ≫ p.ι V (p.obj W X) v ≫ g) : f = g :=
  p.ext fun v => p.ext (h v)

def nested (V W : ModuleCat.{u} k) (X : C) :
    V ⊗[k] W →ₗ[k] (X ⟶ p.obj V (p.obj W X)) :=
  TensorProduct.lift {
    toFun := fun v => (Linear.rightComp k _ (p.ι V _ v)).comp (p.ι W X)
    map_add' := fun a b => LinearMap.ext fun w => by simp [Preadditive.comp_add]
    map_smul' := fun r a => LinearMap.ext fun w => by simp }

def flatten (V W : ModuleCat.{u} k) (X : C) :
    p.obj V (p.obj W X) ⟶ p.obj (V ⊗ W) X :=
  (p.universal V _).desc
    ((p.universal W X).homEquiv.symm.toLinearMap.comp
      (TensorProduct.curry (p.ι (V ⊗ W) X)))

@[reassoc]
theorem ι_flatten (v : V) (w : W) (X : C) :
    p.ι W X w ≫ p.ι V (p.obj W X) v ≫ p.flatten V W X =
      p.ι (V ⊗ W) X (v ⊗ₜ[k] w) := by
  rw [flatten, Universal.fac]
  exact (p.universal W X).fac _ w

def assocIso (V W : ModuleCat.{u} k) (X : C) :
    p.obj (V ⊗ W) X ≅ p.obj V (p.obj W X) where
  hom := (p.universal _ X).desc (p.nested V W X)
  inv := p.flatten V W X
  hom_inv_id := by
    apply p.ext_tensor
    intro v w
    rw [Universal.fac_assoc, comp_id]
    exact (assoc _ _ _).trans (p.ι_flatten v w X)
  inv_hom_id := by
    apply p.ext_nested
    intro v w
    rw [p.ι_flatten_assoc, Universal.fac, comp_id]
    rfl

@[reassoc]
theorem ι_assoc (v : V) (w : W) (X : C) :
    p.ι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ (p.assocIso V W X).hom =
      p.ι W X w ≫ p.ι V (p.obj W X) v :=
  (p.universal _ X).fac _ _

local notation "K" => 𝟙_ (ModuleCat k)

def unitIso (X : C) : p.obj (K) X ≅ X where
  hom := (p.universal _ X).desc (LinearMap.toSpanSingleton k _ (𝟙 X))
  inv := p.ι _ X (1 : k)
  hom_inv_id := by
    apply p.ext
    intro r
    rw [Universal.fac_assoc, comp_id]
    change (r • 𝟙 X) ≫ p.ι (K) X (1 : k) = _
    rw [Linear.smul_comp, id_comp, ← map_smul]
    exact congrArg (p.ι (K) X) (mul_one (r : k))
  inv_hom_id := by
    rw [Universal.fac]
    exact one_smul k _

@[reassoc]
theorem ι_unit (r : k) (X : C) : p.ι (K) X r ≫ (p.unitIso X).hom = r • 𝟙 X :=
  (p.universal _ X).fac _ _

theorem map_id (V : ModuleCat.{u} k) (X : C) : p.map (𝟙 V) (𝟙 X) = 𝟙 _ := by
  apply p.ext
  intro v
  rw [p.ι_map, comp_id, id_comp]
  rfl

theorem map_comp (a : V ⟶ W) (b : W ⟶ Z) (f : X ⟶ Y) (g : Y ⟶ Y') :
    p.map (a ≫ b) (f ≫ g) = p.map a f ≫ p.map b g := by
  apply p.ext
  intro v
  rw [p.ι_map, p.ι_map_assoc, p.ι_map, assoc]
  rfl

theorem ext_three {f g : p.obj ((V ⊗ W) ⊗ Z) X ⟶ Y}
    (h : ∀ v : V, ∀ w : W, ∀ z : Z, p.ι ((V ⊗ W) ⊗ Z) X (v ⊗ₜ[k] w ⊗ₜ[k] z) ≫ f =
      p.ι ((V ⊗ W) ⊗ Z) X (v ⊗ₜ[k] w ⊗ₜ[k] z) ≫ g) : f = g := by
  apply p.ext_tensor
  intro t z
  induction t using TensorProduct.inductionOn with
  | tmul v w => exact h v w z
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, Preadditive.add_comp, Preadditive.add_comp, hx, hy]

end System
end CatLib.Copower
