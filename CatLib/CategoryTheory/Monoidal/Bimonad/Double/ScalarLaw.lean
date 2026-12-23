/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:31:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.ScalarSum
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double

/-! # Finite formulas for the canonical distributive law and the R-matrix -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.ScalarSum
open CategoryTheory MonoidalCategory Category Limits
open Bimonad MonadAlgebras Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {C : Type*} [Category* C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {I : Type} [Finite I] {V : I → C} (s : ScalarGenerators k V) [HasFiniteBiproducts C]

variable {T : Monad C} [IsBimonad T] [T.toFunctor.Additive] [T.toFunctor.Linear k]
  [RigidCategory T.Algebra]
open scoped Centralizer
local notation "P" => scalarCentralizer s (Monad.toFunctor T)
local notation "Q" => relative (T := T) (P)

theorem omega (a : LeftAntipode T) (X : C) (i : I) :
    T.map (biproduct.ι (summand V (tensorLeft X) T.toFunctor) i) ≫ ((Q).omega X).hom =
    ∑ b : Fin (s.count (T.obj (V i))), δ T.toFunctor ((T.obj (V i))ᘁ) (X ⊗ V i) ≫
      ((T.map (rightAdjointMate (T.μ.app (V i))) ≫ a.app (T.obj (V i)) ≫ (T.μ.app (V i))ᘁ ≫
          (T.map (s.incl (T.obj (V i)) b))ᘁ) ⊗ₘ
        (δ T.toFunctor X (V i) ≫ T.obj X ◁ s.proj (T.obj (V i)) b)) ≫
      biproduct.ι (summand V (tensorLeft (T.obj X)) T.toFunctor) (s.label (T.obj (V i)) b) := by
  have h := omega_coefficient (T := T) (P) a X (V i)
  unfold scalarCentralizer at h
  rw [expansion s (tensorLeft (T.obj X)) T.toFunctor, Preadditive.comp_sum,
    Preadditive.comp_sum] at h
  change T.map ((family s (tensorLeft X) T.toFunctor).coeff (V i)) ≫ _ = _ at h
  rw [coeff] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro b _
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [assoc,tensorLeft,curriedTensor]

theorem matrix (X Y : C) :
    (Q).matrix.R.app X Y =
    ∑ b : Fin (s.count Y), X ◁ s.proj Y b ≫ entry (tensorLeft X) T.toFunctor V (s.label Y b) ≫
      T.map (s.incl Y b) ▷ (P X).obj ≫
        ((Q).unit (T.obj Y) ⊗ₘ (Q).map (T.η.app X)) := by
  rw [matrix_formula]
  change (universal s (tensorLeft X) T.toFunctor).part.app Y ≫ _ = _
  rw [formula,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  rw [assoc,assoc]
  rfl

end CatLib.HopfDouble.ScalarSum
