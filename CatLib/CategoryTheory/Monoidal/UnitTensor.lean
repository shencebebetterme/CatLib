/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:43:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitCategory

/-! # Tensor product on the category of units

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
1.8 and 2.21. No braiding is needed to multiply cancellable idempotents.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {A : TensorReassociation C} {I J K : C}
local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

namespace LR
variable (U : A.LR I) (V : A.LR J) (W : A.LR K)

/-- Transport a unit along an isomorphism of its underlying object. -/
def transport (e : J ≅ I) : A.LR J where
  left := NatIso.ofComponents (fun X => (A.tensorRight X).mapIso e ≪≫ U.left.app X) (by
    intro X Y f
    change J ◁ f ≫ e.hom ▷ Y ≫ U.left.hom.app Y =
      (e.hom ▷ X ≫ U.left.hom.app X) ≫ f
    rw [← Category.assoc, A.exchange, Category.assoc, Category.assoc]
    exact congrArg (e.hom ▷ X ≫ ·) (U.left.hom.naturality f))
  right := NatIso.ofComponents (fun X => (A.tensorLeft X).mapIso e ≪≫ U.right.app X) (by
    intro X Y f
    change f ▷ J ≫ Y ◁ e.hom ≫ U.right.hom.app Y =
      (X ◁ e.hom ≫ U.right.hom.app X) ≫ f
    rw [← Category.assoc, ← A.exchange, Category.assoc, Category.assoc]
    exact congrArg (X ◁ e.hom ≫ ·) (U.right.hom.naturality f))
  triangle := U.mixed_triangle e.hom

theorem compatible_transport (e : J ≅ I) : (U.transport e).Compatible U e.hom :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem Compatible.of_comp {U : A.LR I} {V : A.LR J} {W : A.LR K} {f : I ⟶ J}
    {g : J ⟶ K} (h : U.Compatible W (f ≫ g)) (hg : V.Compatible W g) : U.Compatible V f where
  left X := by rw [← hg.left, ← Category.assoc, ← A.right_comp, h.left]
  right X := by rw [← hg.right, ← Category.assoc, ← A.left_comp, h.right]

/-- The unit on `I ⊗ J`, obtained by contracting the second unit. -/
def tensor : A.LR (I ⊗ J) := U.transport (V.right.app I)

/-- The right constraint of `J` contracts `I ⊗ J` compatibly with both units. -/
theorem tensor_fst : (U.tensor V).Compatible U (V.right.hom.app I) :=
  U.compatible_transport _

/-- Formula (1.8) for the left constraint of a tensor product. -/
@[reassoc] theorem tensor_left (X : C) :
    (U.tensor V).left.hom.app X = A.α I J X ≫ I ◁ V.left.hom.app X ≫ U.left.hom.app X := by
  rw [← Category.assoc, V.triangle]
  rfl

variable [A.Coherent]

/-- Formula (1.8) for the right constraint of a tensor product. -/
@[reassoc] theorem tensor_right (X : C) :
    A.α X I J ≫ (U.tensor V).right.hom.app X = U.right.hom.app X ▷ J ≫ V.right.hom.app X := by
  change A.α X I J ≫ X ◁ V.right.hom.app I ≫ U.right.hom.app X = _
  rw [← Category.assoc, ← V.right_tensor]
  exact (V.right.hom.naturality (U.right.hom.app X)).symm

theorem tensor_snd : (U.tensor V).Compatible V (U.left.hom.app J) := by
  rw [compatible_iff_eq_comparison]
  apply ((V.right.app (I ⊗ J)).eq_inv_comp).mpr
  change V.right.hom.app (I ⊗ J) ≫ U.left.hom.app J = (U.tensor V).left.hom.app J
  rw [← show U.left.hom.app J ▷ J ≫ V.right.hom.app J =
      V.right.hom.app (I ⊗ J) ≫ U.left.hom.app J from V.right.hom.naturality _,
    tensor_left, ← V.self, ← U.left_tensor, Category.assoc]
  exact congrArg (A.α I J J ≫ ·) (U.left.hom.naturality (V.left.hom.app J)).symm

/-- The associator itself is an arrow of units. -/
theorem tensor_assoc :
    ((U.tensor V).tensor W).Compatible (U.tensor (V.tensor W)) (A.α I J K) := by
  apply Compatible.of_comp _ (U.tensor_fst (V.tensor W))
  have h : A.α I J K ≫ (V.tensor W).right.hom.app I =
      W.right.hom.app (I ⊗ J) ≫ V.right.hom.app I :=
    (V.tensor_right W I).trans (W.right.hom.naturality _)
  rw [h]
  exact ((U.tensor V).tensor_fst W).comp (U.tensor_fst V)

omit [A.Coherent] in
/-- Tensoring the maps of a pair of compatible arrows preserves compatibility. -/
theorem Compatible.tensor {I' J' : C} {U : A.LR I} {V : A.LR J} {U' : A.LR I'} {V' : A.LR J'}
    {f : I ⟶ I'} {g : J ⟶ J'} (hf : U.Compatible U' f) (hg : V.Compatible V' g) :
    (U.tensor V).Compatible (U'.tensor V') (A.map f g) := by
  apply Compatible.of_comp _ (U'.tensor_fst V')
  rw [map_left_right, Category.assoc,
    show f ▷ J' ≫ V'.right.hom.app I' = V'.right.hom.app I ≫ f from V'.right.hom.naturality f,
    ← Category.assoc, hg.right]
  exact (U.tensor_fst V).comp hf

end LR

/-- Kock 2.21. Transfer the LR product to Saavedra units. -/
def Saavedra.tensor [A.Coherent] (S : A.Saavedra I) (T : A.Saavedra J) :
    A.Saavedra (I ⊗ J) := (S.toLR.tensor T.toLR).toSaavedra

/-- The multiplication contracts the two middle factors and then the first
two. The expression is well typed even without strict associativity. -/
theorem Saavedra.tensor_mul [A.Coherent] (S : A.Saavedra I) (T : A.Saavedra J) :
    (S.tensor T).mul.hom =
      (I ⊗ J) ◁ S.toLR.left.hom.app J ≫ T.toLR.right.hom.app I ▷ J := by
  have h := ((S.toLR.tensor T.toLR).self)
  change (S.toLR.tensor T.toLR).left.hom.app (I ⊗ J) = _
  rw [h, ← (S.toLR.tensor_snd T.toLR).right, T.toLR.right_tensor, ← T.toLR.self,
    T.toLR.triangle]

namespace LRUnit
variable (A) [A.Coherent]

/-- The tensor, its action on maps, and reassociation are all inherited
from the ambient category. -/
def tensorReassociation : TensorReassociation A.LRUnit where
  tensor U V := ⟨_, U.unit.tensor V.unit⟩
  map f g := ⟨_, f.property.tensor g.property⟩
  map_id _ _ := Subsingleton.elim _ _
  map_comp _ _ _ _ := Subsingleton.elim _ _
  α U V W := ⟨_, U.unit.tensor_assoc V.unit W.unit⟩
  naturality _ _ _ := Subsingleton.elim _ _

instance : (tensorReassociation A).Coherent where
  iso _ _ _ := inferInstance
  pent _ _ _ _ := Subsingleton.elim _ _

/-- The forgetful functor is strictly multiplicative. -/
def forgetComparison : (tensorReassociation A).Comparison A (forget A) where
  μ _ _ := Iso.refl _
  natural _ _ := by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  assoc _ _ _ := by
    simp only [Iso.refl_hom, left, right, A.map_id, Category.id_comp, Category.comp_id]
    rfl

end LRUnit
end CatLib.TensorReassociation
