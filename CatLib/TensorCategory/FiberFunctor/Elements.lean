/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
/-! # Monoidal functors to modules, on elements -/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- The image in `F (A ⊗ B)` of the pure tensor of `a` and `b`. -/
noncomputable def tensorImage (A B : C) : F.obj A →ₗ[k] F.obj B →ₗ[k] F.obj (A ⊗ B) :=
  (TensorProduct.mk k (F.obj A) (F.obj B)).compr₂ (μ F A B).hom

/-- The comparison `δ`, as a linear map into the tensor product of modules. -/
noncomputable def tensorSplit (A B : C) : F.obj (A ⊗ B) →ₗ[k] F.obj A ⊗[k] F.obj B :=
  (δ F A B).hom

/-- `tensorSplit` undoes `μ` on pure tensors. -/
theorem tensorSplit_tensorImage (A B : C) (a : F.obj A) (b : F.obj B) :
    tensorSplit F A B (tensorImage F A B a b) = a ⊗ₜ b :=
  congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b)) (Functor.Monoidal.μ_δ F A B)

/-- Linear maps out of `F (A ⊗ B)` agree if they agree on images of pure tensors. -/
theorem linearMap_ext_tensorImage {A B : C} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : F.obj (A ⊗ B) →ₗ[k] M}
    (h : ∀ a b, f (tensorImage F A B a b) = g (tensorImage F A B a b)) : f = g := by
  have h' : f ∘ₗ (μ F A B).hom = g ∘ₗ (μ F A B).hom := TensorProduct.ext' h
  ext x
  have hx : (μ F A B).hom ((δ F A B).hom x) = x :=
    congrArg (fun f => (ModuleCat.Hom.hom f) x) (Functor.Monoidal.δ_μ F A B)
  rw [← hx]
  exact LinearMap.congr_fun h' _

/-- Linear maps out of `F ((A ⊗ B) ⊗ E)` agree if they agree on images of pure tensors. -/
theorem linearMap_ext_tensorImage₃ {A B E : C} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : F.obj ((A ⊗ B) ⊗ E) →ₗ[k] M}
    (h : ∀ a b e, f (tensorImage F _ E (tensorImage F A B a b) e) =
      g (tensorImage F _ E (tensorImage F A B a b) e)) : f = g := by
  refine linearMap_ext_tensorImage F fun x e => ?_
  have h' : f ∘ₗ (tensorImage F _ E).flip e = g ∘ₗ (tensorImage F _ E).flip e :=
    linearMap_ext_tensorImage F fun a b => h a b e
  exact LinearMap.congr_fun h' x

/-- The image of `f ▷ B` acts on the first factor. -/
theorem map_whiskerRight_tensorImage {A A' : C} (f : A ⟶ A') (B : C) (a : F.obj A)
    (b : F.obj B) :
    (F.map (f ▷ B)).hom (tensorImage F A B a b) = tensorImage F A' B ((F.map f).hom a) b :=
  (congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b)) (μ_natural_left F f B)).symm

/-- The image of `A ◁ g` acts on the second factor. -/
theorem map_whiskerLeft_tensorImage (A : C) {B B' : C} (g : B ⟶ B') (a : F.obj A)
    (b : F.obj B) :
    (F.map (A ◁ g)).hom (tensorImage F A B a b) = tensorImage F A B' a ((F.map g).hom b) :=
  (congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b)) (μ_natural_right F A g)).symm

/-- The image of the associator moves the brackets. -/
theorem map_associator_tensorImage (A B E : C) (a : F.obj A) (b : F.obj B) (e : F.obj E) :
    (F.map (α_ A B E).hom).hom (tensorImage F _ E (tensorImage F A B a b) e) =
      tensorImage F A _ a (tensorImage F B E b e) :=
  congrArg (fun f => (ModuleCat.Hom.hom f) ((a ⊗ₜ[k] b) ⊗ₜ[k] e))
    (Functor.LaxMonoidal.associativity F A B E)

/-- The vector of `F 𝟙` that is the unit. -/
noncomputable def unitVector : F.obj (𝟙_ C) := (ε F).hom (1 : k)

/-- Every vector of `F 𝟙` is a multiple of the unit vector. -/
theorem eq_smul_unitVector (x : F.obj (𝟙_ C)) : x = (η F).hom x • unitVector F := by
  have hx : (ε F).hom ((η F).hom x) = x :=
    congrArg (fun f => (ModuleCat.Hom.hom f) x) (Functor.Monoidal.η_ε F)
  have h1 : ((η F).hom x : k) = ((η F).hom x : k) • (1 : k) := (mul_one _).symm
  exact hx.symm.trans ((congrArg (ε F).hom h1).trans (map_smul _ _ _))

/-- The coordinate of the unit vector is one. -/
theorem η_unitVector : (η F).hom (unitVector F) = (1 : k) :=
  congrArg (fun f => (ModuleCat.Hom.hom f) (1 : k)) (Functor.Monoidal.ε_η F)

/-- The image of the left unitor forgets the unit vector. -/
theorem map_leftUnitor_tensorImage (A : C) (a : F.obj A) :
    (F.map (λ_ A).hom).hom (tensorImage F _ A (unitVector F) a) = a :=
  ((congrArg (fun f => (ModuleCat.Hom.hom f) ((1 : k) ⊗ₜ[k] a))
    (Functor.LaxMonoidal.left_unitality F A)).symm.trans (one_smul k a))

/-- The image of the right unitor forgets the unit vector. -/
theorem map_rightUnitor_tensorImage (A : C) (a : F.obj A) :
    (F.map (ρ_ A).hom).hom (tensorImage F A _ a (unitVector F)) = a :=
  ((congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] (1 : k)))
    (Functor.LaxMonoidal.right_unitality F A)).symm.trans (one_smul k a))

end CategoryTheory.FibreFunctor

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided]

/-- The image of the braiding exchanges the factors. -/
theorem map_braiding_tensorImage (A B : C) (a : F.obj A) (b : F.obj B) :
    (F.map (β_ A B).hom).hom (tensorImage F A B a b) = tensorImage F B A b a :=
  congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b))
    (Functor.LaxBraided.braided (F := F) A B)

end CategoryTheory.FibreFunctor
