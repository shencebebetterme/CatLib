/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:12:23 +08:00
-/
module

public import CatLib.NumberTheory.TotalPositivitySum
public import CatLib.TwoCategory.Components
public import CatLib.CategoryTheory.Bicategory.SquaredNorm
import CatLib.CategoryTheory.Semisimple.EndSimple
import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Dimension.Intrinsic

/-! # Intrinsic dimension of simple loops

For a simple object `X`, the category `X ⟶ X` is fusion under horizontal
composition. Its intrinsic global dimension sums the squared norms of
all simple loops. No pivotal structure is required.

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §1.2, in particular Proposition 1.2.27.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace TwoCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] (X : B) [SimpleObject X]

/-- The categorical global dimension of the fusion category `X ⟶ X`. -/
def loopDim : k :=
  letI := endRigid X
  TensorCategory.globalDim k (X ⟶ X)

open CategoryTheory.Bicategory

/-- Monoidal duals of simple loops compute their bicategorical squared norms.
Only the hom categories need to be finite semisimple. -/
theorem loopSquaredNorm (f : X ⟶ X) [Simple f] :
    letI := endFusion k X
    letI := endRigid X
    letI := AdmitsFusion.ofExisting k (X ⟶ X)
    Bicategory.squaredNorm k f = CatLib.squaredNorm k f := by
  let := endFusion k X
  let := endRigid X
  let := AdmitsFusion.ofExisting k (X ⟶ X)
  obtain ⟨e⟩ := CatLib.TensorCategory.nonempty_iso_rightDual_rightDual k f
  rw [Bicategory.squaredNorm_eq_squaredNormWith k
    (LocallyLinear.whiskerLeft_smul (k := k)) (LocallyLinear.smul_whiskerRight (k := k))
    (adjunctionOfPairing f (fᘁ : X ⟶ X)) (adjunctionOfPairing (fᘁ : X ⟶ X)
      ((fᘁ : X ⟶ X)ᘁ : X ⟶ X)) e
    ((LocallyFiniteSemisimple.homSemisimple (k := k) X X).end_eq_smul_id),
    CatLib.TensorCategory.squaredNorm_eq_squaredNormOf k f e, Bicategory.squaredNormWith]
  rfl

/-- The hom dimension on the diagonal is the intrinsic loop dimension. -/
theorem homDim_self : Bicategory.homDim k X X = loopDim k X := by
  let := endFusion k X
  let := endRigid X
  let := AdmitsFusion.ofExisting k (X ⟶ X)
  unfold loopDim
  rw [CatLib.TensorCategory.globalDim_eq_finsum, Bicategory.homDim]
  exact finsum_congr fun q => loopSquaredNorm k X q.rep

variable [CharZero k]

theorem loopDim_totallyPositive : IsTotallyPositiveAlgebraic (loopDim k X) := by
  let := endFusion k X
  exact FusionCategory.intrinsicDim_totallyPositive k (X ⟶ X)

theorem loopDim_ne_zero : loopDim k X ≠ 0 :=
  (loopDim_totallyPositive k X).ne_zero

theorem loopDim_eq_one_iff :
    loopDim k X = 1 ↔ Subsingleton (SimpleClass (X ⟶ X)) := by
  let := endFusion k X
  exact FusionCategory.intrinsicDim_eq_one_iff k (X ⟶ X)

end TwoCategory
end CatLib
