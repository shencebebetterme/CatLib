/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:36:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Commuting
public import CatLib.CategoryTheory.Abelian.DeligneExact
public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom

/-! # Relative exact sequences in the action picture

Following Etingof–Gelaki §2.8, use the action of B on N = C ⊠ M.
The action functor evaluated at m is X ↦ X ⊙ (𝟙 ⊠ m). We retain only
the comparisons used in the dimension argument.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence

universe l v
variable {k : Type l} [Field k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M]
    [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

/-- Inclusion of the unit slice in C ⊠ M. -/
abbrev slice (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : M ⥤ N :=
  Prod.sectR (𝟙_ C) M ⋙ T.tensor.obj

def sliceHom (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) (m n : M) :
    (m ⟶ n) ≃ₗ[k] ((slice T).obj m ⟶ (slice T).obj n) :=
  (TensorProduct.lid k (m ⟶ n)).symm.trans
    ((TensorProduct.congr (IsSumOfTensorUnits.scalar (C := C) k).symm
      (LinearEquiv.refl k (m ⟶ n))).trans (T.exteriorHomEquiv (𝟙_ C) (𝟙_ C) m n))

theorem sliceHom_apply {m n : M} (f : m ⟶ n) : sliceHom T m n f = (slice T).map f := by
  change T.exteriorHomEquiv _ _ _ _
    (TensorProduct.tmul k ((IsSumOfTensorUnits.scalar (C := C) k).symm 1) f) = _
  have e : (IsSumOfTensorUnits.scalar (C := C) k).symm 1 = 𝟙 _ :=
    congrArg (fun x : End (𝟙_ C) => x.asHom) (map_one (TensorCategory.unitEndEquiv (C := C) (k := k)))
  rw [e,T.exteriorHomEquiv_tmul]
  rfl

theorem slice_nonzero {m : M} (hm : ¬ IsZero m) : ¬ IsZero ((slice T).obj m) := by
  intro z
  apply hm
  apply (IsZero.iff_id_eq_zero _).mpr
  exact (sliceHom T m m).injective (z.eq_of_src _ _)

/-- Restriction of the action to A, and the commuting right translations
by C. Only the objectwise isomorphisms are needed. -/
structure Extends (i : A ⥤ B) (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : Prop where
  restrict : ∀ X m, Nonempty (i.obj X ⊙ₗ (slice T).obj m ≅ (slice T).obj (X ⊙ₗ m))
  translate : ∀ Y : C, ∃ R : N ⥤ N, R.Additive ∧ PreservesFiniteLimits R ∧
    PreservesFiniteColimits R ∧
    (∀ X : B, ∀ n : N, Nonempty (R.obj (X ⊙ₗ n) ≅ X ⊙ₗ R.obj n)) ∧
    ∀ X m, Nonempty (R.obj (T.tensor.obj.obj (X,m)) ≅ T.tensor.obj.obj (X ⊗ Y,m))

/-- The kernel consists of objects whose action takes the unit slice to itself. -/
def kernel (B : Type*) [Category.{v} B] [MonoidalCategory B] [MonoidalLeftAction B N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : ObjectProperty B :=
  fun X => ∀ m, (slice T).essImage (X ⊙ₗ (slice T).obj m)

/-- Quotient formulation of normality, tested against all objects in the
unit slice. The quotient of X must work simultaneously at every m. -/
def Normal (B : Type*) [Category.{v} B] [MonoidalCategory B] [MonoidalLeftAction B N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : Prop :=
  ∀ X : B, ∃ (Y : B) (p : X ⟶ Y), Epi p ∧ kernel B T Y ∧
    ∀ m n (f : X ⊙ₗ (slice T).obj m ⟶ (slice T).obj n),
      ∃ g : Y ⊙ₗ (slice T).obj m ⟶ (slice T).obj n, (p ⊵ₗ (slice T).obj m) ≫ g = f

end RelativeSequence
end CatLib
