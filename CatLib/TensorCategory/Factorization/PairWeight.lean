/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:33:41 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Dimension
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Regular weights for a two-sided orbit -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C

/-- Hom weight of the regular projective along a tensor functor. -/
def weight (Z : B) : ℝ :=
  ∑ x : SimpleClass A, (Module.finrank k (i.obj ((P).obj x) ⟶ Z) : ℝ) * fpDim k x.rep

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
theorem weight_iso {Z W : B} (e : Z ≅ W) : weight (k := k) i Z = weight (k := k) i W := by
  simp only [weight,(Linear.homCongr k (Iso.refl _) e).finrank_eq]

theorem weight_left (X : A) (Z : B) :
    weight (k := k) i (i.obj X ⊗ Z) = fpDim k X * weight (k := k) i Z := by
  let := TensorFunctor.colimits k (F := i)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let a := Adjunction.ofIsLeftAdjoint i
  let := mapExactPairing i X (Xᘁ)
  have e : weight (k := k) i Z = fpDim k (i.rightAdjoint.obj Z) := by
    rw [(P).fpDim_sum_hom k]
    simp only [weight,(LinearAdjunction.homEquiv k a _ Z).finrank_eq]
  rw [e,← fpDim_tensor,(P).fpDim_sum_hom k]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (tensorLeftHomLinearEquiv k _ (i.obj X) (i.obj (Xᘁ)) Z).finrank_eq,
    (Linear.homCongr k (Functor.Monoidal.μIso i (Xᘁ) ((P).obj s)) (Iso.refl Z)).finrank_eq,
    ← (LinearAdjunction.homEquiv k a _ Z).finrank_eq,
    (tensorLeftHomLinearEquiv k _ X (Xᘁ) _).finrank_eq]

theorem weight_right (X : A) (Z : B) :
    weight (k := k) i (Z ⊗ i.obj X) = fpDim k X * weight (k := k) i Z := by
  let := TensorFunctor.colimits k (F := i)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let a := Adjunction.ofIsLeftAdjoint i
  let := mapExactPairing i (ᘁX) X
  have e : weight (k := k) i Z = fpDim k (i.rightAdjoint.obj Z) := by
    rw [(P).fpDim_sum_hom k]
    simp only [weight,(LinearAdjunction.homEquiv k a _ Z).finrank_eq]
  rw [e,mul_comm,← fpDim_tensor,(P).fpDim_sum_hom k]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (tensorRightHomLinearEquiv k _ (i.obj (ᘁX)) (i.obj X) Z).finrank_eq,
    (Linear.homCongr k (Functor.Monoidal.μIso i ((P).obj s) (ᘁX)) (Iso.refl Z)).finrank_eq,
    ← (LinearAdjunction.homEquiv k a _ Z).finrank_eq,
    (tensorRightHomLinearEquiv k _ (ᘁX) X _).finrank_eq]

/-- Coefficient of the ordered product of the two regular projectives. -/
def pairWeight (Z : B) : ℝ :=
  ∑ x : SimpleClass A, ∑ y : SimpleClass C,
    (Module.finrank k (i.obj ((P).obj x) ⊗ j.obj ((Q).obj y) ⟶ Z) : ℝ) *
      fpDim k x.rep * fpDim k y.rep


local notation "w" => pairWeight (k := k) i j

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [j.Additive] [j.Monoidal] [IsTensorFunctor k j] in
theorem pairWeight_rows (Z : B) :
    w Z = ∑ y : SimpleClass C,
      weight (k := k) i (Z ⊗ (j.obj ((Q).obj y))ᘁ) * fpDim k y.rep := by
  unfold pairWeight weight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(tensorRightHomLinearEquiv k _ _ ((j.obj ((Q).obj y))ᘁ) Z).finrank_eq]

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [j.Additive] [j.Monoidal] [IsTensorFunctor k j] in
theorem pairWeight_columns (Z : B) :
    w Z = ∑ x : SimpleClass A,
      weight (k := k) j ((ᘁ(i.obj ((P).obj x))) ⊗ Z) * fpDim k x.rep := by
  unfold pairWeight weight
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(tensorLeftHomLinearEquiv k _ (ᘁ(i.obj ((P).obj x))) _ Z).finrank_eq,mul_right_comm]

omit [j.Additive] [j.Monoidal] [IsTensorFunctor k j] in
theorem pairWeight_left (X : A) (Z : B) :
    w (i.obj X ⊗ Z) = fpDim k X * w Z := by
  rw [pairWeight_rows,pairWeight_rows,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [weight_iso i (α_ _ _ _),weight_left,mul_assoc]

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
theorem pairWeight_right (Y : C) (Z : B) :
    w (Z ⊗ j.obj Y) = fpDim k Y * w Z := by
  rw [pairWeight_columns,pairWeight_columns,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight_iso j (α_ _ _ _).symm,weight_right,mul_assoc]

end CatLib.FiniteFactorization
