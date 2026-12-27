/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Coherence
public import CatLib.FusionCategory.FusionChannels.Unitors
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # The linear monoidal category of fusion channels

Each recoupling system determines a tensor product and associator on finite-dimensional
graded spaces. When this tensor product admits duals, the homogeneous lines give its
full set of simples, and the category is fusion.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CatLib.FusionChannels

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- Pure tensors determine a morphism out of the tensor product. -/
theorem tensor_hom_ext {X Y Z : GradedVec k I} {f g : N.tensor X Y ⟶ Z}
    (h : ∀ a b c (x : Fiber X a) (y : Fiber Y b),
      component f c (N.pure X Y a b c x y) = component g c (N.pure X Y a b c x y)) : f = g :=
  hom_ext fun c ↦ N.tensor_ext X Y c fun a b _ x y ↦ h a b c x y

theorem tensorHom_id (X Y : GradedVec k I) : N.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (N.tensor X Y) := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_comp {X Y Z X' Y' Z' : GradedVec k I}
    (f : X ⟶ Y) (g : X' ⟶ Y') (p : Y ⟶ Z) (q : Y' ⟶ Z') :
    N.tensorHom f g ≫ N.tensorHom p q = N.tensorHom (f ≫ p) (g ≫ q) := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_whisker {X Y X' Y' : GradedVec k I} (f : X ⟶ Y) (g : X' ⟶ Y') :
    N.tensorHom f g = N.tensorHom f (𝟙 X') ≫ N.tensorHom (𝟙 Y) g := by
  rw [tensorHom_comp, Category.comp_id, Category.id_comp]

section Linearity

variable {X Y Z : GradedVec k I}

omit [Fintype I] [DecidableEq I] in
@[simp] theorem component_zero_apply (c : I) (x : Fiber X c) :
    component (0 : X ⟶ Y) c x = 0 := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem component_add_apply (f g : X ⟶ Y) (c : I) (x : Fiber X c) :
    component (f + g) c x = component f c x + component g c x := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem component_smul_apply (r : k) (f : X ⟶ Y) (c : I) (x : Fiber X c) :
    component (r • f) c x = r • component f c x := rfl

theorem tensorHom_id_zero : N.tensorHom (𝟙 X) (0 : Y ⟶ Z) = 0 := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_zero_id : N.tensorHom (0 : Y ⟶ Z) (𝟙 X) = 0 := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_id_add (f g : Y ⟶ Z) :
    N.tensorHom (𝟙 X) (f + g) = N.tensorHom (𝟙 X) f + N.tensorHom (𝟙 X) g := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_add_id (f g : Y ⟶ Z) :
    N.tensorHom (f + g) (𝟙 X) = N.tensorHom f (𝟙 X) + N.tensorHom g (𝟙 X) := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_id_smul (r : k) (f : Y ⟶ Z) :
    N.tensorHom (𝟙 X) (r • f) = r • N.tensorHom (𝟙 X) f := by
  apply N.tensor_hom_ext
  intros
  simp

theorem tensorHom_smul_id (r : k) (f : Y ⟶ Z) :
    N.tensorHom (r • f) (𝟙 X) = r • N.tensorHom f (𝟙 X) := by
  apply N.tensor_hom_ext
  intros
  simp

end Linearity

variable {N}

/-- Graded spaces with the associator specified by the recoupling coefficients `A`. -/
def Recoupling.Space (_A : N.Recoupling k) := GradedVec k I

namespace Recoupling

variable (A : N.Recoupling k)

instance : Category A.Space := inferInstanceAs (Category (GradedVec k I))
instance : Abelian A.Space := inferInstanceAs (Abelian (GradedVec k I))
instance : Linear k A.Space := inferInstanceAs (Linear k (GradedVec k I))
instance : LocallyFinite k A.Space := GradedVec.locallyFinite k

/-- The tensor product sums over the allowed channels. Its associator is the
change of basis prescribed by the recoupling coefficients. -/
instance monoidal : MonoidalCategory A.Space where
  tensorObj := N.tensor
  whiskerLeft X _ _ g := N.tensorHom (𝟙 X) g
  whiskerRight f Y := N.tensorHom f (𝟙 Y)
  tensorHom := N.tensorHom
  tensorUnit := N.tensorUnit k
  associator := FusionChannels.associator A
  leftUnitor := N.leftUnitor
  rightUnitor := N.rightUnitor
  tensorHom_def := N.tensorHom_whisker
  id_tensorHom_id := N.tensorHom_id
  tensorHom_comp_tensorHom := N.tensorHom_comp
  whiskerLeft_id := N.tensorHom_id
  id_whiskerRight := N.tensorHom_id
  associator_naturality := FusionChannels.associator_naturality A
  leftUnitor_naturality := N.leftUnitor_naturality
  rightUnitor_naturality := N.rightUnitor_naturality
  pentagon := FusionChannels.associator_pentagon A
  triangle := N.triangle A

/-- The two whiskerings are additive on degree-preserving maps. -/
instance monoidalPreadditive : MonoidalPreadditive A.Space where
  whiskerLeft_zero := N.tensorHom_id_zero
  zero_whiskerRight := N.tensorHom_zero_id
  whiskerLeft_add := N.tensorHom_id_add
  add_whiskerRight := N.tensorHom_add_id

/-- The two whiskerings also respect multiplication by scalars in the base field. -/
instance monoidalLinear : MonoidalLinear k A.Space where
  whiskerLeft_smul _ _ _ r f := N.tensorHom_id_smul r f
  smul_whiskerRight r _ _ f _ := N.tensorHom_smul_id r f

/-- Finite graded spaces are semisimple. Their finitely many homogeneous lines
exhaust the simple classes and their unit line has endomorphism ring `k`. -/
instance fusion [RigidCategory A.Space] : IsFusionCategory k A.Space := by
  let : Finite (SimpleClass A.Space) := GradedVec.finite_simpleClasses k
  let : IsMultitensorCategory k A.Space := {}
  exact IsFusionCategory.ofSemisimple k A.Space (GradedVec.semisimple k)
    (GradedVec.line_scalars k N.unit)

end Recoupling

end CatLib.FusionChannels
