/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:43:36 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.Models.FiniteVectorSpaces.Dimension
public import CatLib.Models.FiniteVectorSpaces.Fusion

/-! # Concrete representatives of the Witt group

A binary sum is represented by the braided matrix Deligne product and zero by
finite-dimensional vector spaces. Thus every group element admits a single
categorical representative and, by dimension descent, a completely anisotropic one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The braided Deligne product of two nondegenerate braided fusion categories. -/
abbrev Model.tensor (X Y : Model k) : Model k :=
  ofCategory k (FusionProduct k X.C Y.C) (fusionProduct_nondegenerate k X.C Y.C X.nd Y.nd)

/-- The two unit slices are complementary braided embeddings. -/
def Model.tensorProduct (X Y : Model k) : Product X Y (X.tensor Y) where
  F := leftFactor k X.C Y.C
  G := rightFactor k X.C Y.C
  ff := leftFullyFaithful k X.C Y.C
  gg := rightFullyFaithful k X.C Y.C
  centralizer := right_essImage_iff k X.C Y.C X.nd

/-- The category of finite-dimensional vector spaces, with its ordinary symmetry. -/
abbrev vec (k : Type u) [Field k] [IsAlgClosed k] : Model k := by
  refine ofCategory k (FGModuleCat.{u} k) ?_
  apply (isMugerNondegenerate_iff k).mpr
  exact fun i _ => (fusionGlobalFPDim_eq_one_iff_unitClass k).mp
    (FiniteVectorSpaces.fusionGlobalFPDim_eq_one k) i

variable [CharZero k]

/-- In the concrete model `[C ⊠ D] = [C] + [D]`. -/
@[simp] theorem tensor_class (X Y : Model k) :
    classOf (X.tensor Y) = classOf X + classOf Y := (X.tensorProduct Y).add.symm

/-- The neutral class is represented by `Vec`. -/
@[simp] theorem vec_zero : classOf (vec k) = 0 :=
  zero_of_units _ ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp
    (FiniteVectorSpaces.fusionGlobalFPDim_eq_one k))

/-- Every Witt class is represented by a single nondegenerate braided fusion category. -/
theorem classOf_surjective : Function.Surjective (classOf (k := k)) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (relations k) x
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact ⟨vec k, vec_zero.trans (map_zero _).symm⟩
  | of X => exact ⟨X,rfl⟩
  | neg X _ => exact ⟨X.reverse, (reverse_class X).trans (map_neg _ _).symm⟩
  | add a b i j =>
    obtain ⟨X,hX⟩ := i
    obtain ⟨Y,hY⟩ := j
    exact ⟨X.tensor Y, by rw [tensor_class,hX,hY,map_add]⟩

/-- Every element of the Witt group has a completely anisotropic representative. -/
theorem exists_anisotropic (x : WittGroup k) :
    ∃ X : Model k, IsCompletelyAnisotropic k X.C ∧ classOf X = x := by
  obtain ⟨Y,rfl⟩ := classOf_surjective x
  obtain ⟨X,_,a,e⟩ := exists_anisotropic_reduction Y
  exact ⟨X,a,e.symm⟩

end CatLib.Witt
