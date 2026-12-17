/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Convolution
public import Mathlib.Algebra.Category.ModuleCat.Products

/-! # Homogeneous pure tensors in a convolution component -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct DirectSum

namespace CatLib.GradedVec

universe u
variable {k G : Type u} [CommRing k] [Monoid G]

attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- The tensor of `x` of degree `a` and `y` of degree `b` lies in degree `g = a * b`. -/
def pureTensor (X Y : Discrete G ⥤ ModuleCat.{u} k) {a b g : G} (h : a * b = g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) : (X ⊗ Y).obj ⟨g⟩ :=
  convolutionι X Y a b g h (x ⊗ₜ[k] y)

variable (X Y : Discrete G ⥤ ModuleCat.{u} k) {a b g : G} (h : a * b = g)

@[simp] lemma pureTensor_zero_left (y : Y.obj ⟨b⟩) : pureTensor X Y h 0 y = 0 := by
  simp [pureTensor]

@[simp] lemma pureTensor_zero_right (x : X.obj ⟨a⟩) : pureTensor X Y h x 0 = 0 := by
  simp [pureTensor]

@[simp] lemma pureTensor_add_left (x x' : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    pureTensor X Y h (x + x') y = pureTensor X Y h x y + pureTensor X Y h x' y := by
  simp [pureTensor, TensorProduct.add_tmul]

@[simp] lemma pureTensor_add_right (x : X.obj ⟨a⟩) (y y' : Y.obj ⟨b⟩) :
    pureTensor X Y h x (y + y') = pureTensor X Y h x y + pureTensor X Y h x y' := by
  simp [pureTensor, TensorProduct.tmul_add]

@[simp] lemma pureTensor_smul_left (r : k) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    pureTensor X Y h (r • x) y = r • pureTensor X Y h x y := by
  simp [pureTensor, ← TensorProduct.smul_tmul']

@[simp] lemma pureTensor_smul_right (r : k) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    pureTensor X Y h x (r • y) = r • pureTensor X Y h x y := by
  simp [pureTensor]

@[simp] theorem whiskerLeft_pureTensor {Z} (f : Y ⟶ Z) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    (X ◁ f).app ⟨g⟩ (pureTensor X Y h x y) = pureTensor X Z h x (f.app ⟨b⟩ y) :=
  congr($(convolutionι_whiskerLeft X f a b g h) (x ⊗ₜ[k] y))

@[simp] theorem whiskerRight_pureTensor {W} (f : X ⟶ W) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    (f ▷ Y).app ⟨g⟩ (pureTensor X Y h x y) = pureTensor W Y h (f.app ⟨a⟩ x) y :=
  congr($(convolutionι_whiskerRight f Y a b g h) (x ⊗ₜ[k] y))

@[simp] theorem tensorHom_pureTensor {W Z} (f : X ⟶ W) (f' : Y ⟶ Z)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    (f ⊗ₘ f').app ⟨g⟩ (pureTensor X Y h x y) = pureTensor W Z h (f.app ⟨a⟩ x) (f'.app ⟨b⟩ y) := by
  rw [tensorHom_def]
  simp

/-- A homogeneous convolution component is spanned by pure tensors. Any additive
property holding on those tensors holds on every element of the component. -/
theorem convolution_induction (g : G) (P : (X ⊗ Y).obj ⟨g⟩ → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (pure : ∀ a b (h : a * b = g) x y, P (pureTensor X Y h x y)) (z : (X ⊗ Y).obj ⟨g⟩) :
    P z := by
  classical
  let J := {p : G × G // p.1 * p.2 = g}
  let V (p : J) := X.obj ⟨p.val.1⟩ ⊗ Y.obj ⟨p.val.2⟩
  let e := (ModuleCat.coprodIsoDirectSum V).toLinearEquiv.symm
  obtain ⟨w, rfl⟩ := e.surjective z
  refine DirectSum.induction_on (motive := fun t ↦ P (e t)) w ?_ ?_ ?_
  · rw [map_zero]
    exact zero
  rotate_left
  · intro u v hu hv
    rw [map_add]
    exact add _ _ hu hv
  intro p t
  have inc (t : V p) :
      e (DirectSum.of (fun i ↦ ↑(V i)) p t) = convolutionι X Y _ _ g p.property t :=
    congr($(ModuleCat.lof_coprodIsoDirectSum_inv V p) t)
  rw [inc]
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact pure _ _ p.property x y
  | add u v hu hv => simpa using add _ _ hu hv

/-- The ordinary associator rebrackets a pure tensor, preserving its three vectors. -/
theorem associator_hom_pureTensor (Z : Discrete G ⥤ ModuleCat.{u} k)
    {a b c ab g : G} (hab : a * b = ab) (hg : ab * c = g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    (α_ X Y Z).hom.app ⟨g⟩ (pureTensor (X ⊗ Y) Z hg (pureTensor X Y hab x y) z) =
      pureTensor X (Y ⊗ Z) (by simpa [← hab, mul_assoc] using hg) x (pureTensor Y Z rfl y z) := by
  subst ab
  classical
  let A := family k G X
  let B := family k G Y
  let C := family k G Z
  have assocApp : (α_ X Y Z).hom.app ⟨g⟩ = (GradedObject.Monoidal.associator A B C).hom g := by
    change ((whiskerRightIso (Iso.refl _) _ ≪≫ α_ A B C ≪≫ whiskerLeftIso A (Iso.refl _)).hom) g = _
    simp only [whiskerRightIso_refl, whiskerLeftIso_refl, Iso.refl_trans, Iso.trans_refl]
    rfl
  rw [assocApp]
  exact congr($(GradedObject.Monoidal.ιTensorObj₃'_associator_hom A B C a b c g hg)
    ((x ⊗ₜ[k] y) ⊗ₜ[k] z))

end CatLib.GradedVec
