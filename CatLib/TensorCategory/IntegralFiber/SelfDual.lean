/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:14:23 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness
public import CatLib.TensorCategory.Distinguished.Invertible
public import CatLib.TensorCategory.IntegralFiber.Basic

/-! # Self-duality of the integral regular projective (EGNO 6.4.5)

The distinguished object has one-dimensional fiber. The duality formula
of §6.4 then shows that a regular projective and its dual have the same
multiplicities. This only identifies these objects up to isomorphism.
It does not choose a pivotal structure.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory GrothendieckRing
set_option backward.isDefEq.respectTransparency false
universe u w

namespace QuasiFiberStructure
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F : C ⥤ ModuleCat.{w} k} (J : QuasiFiberStructure k F)

include J in
/-- A tensor-invertible object has one-dimensional fiber. -/
theorem finrank_of_invertible {X : C} (h : IsTensorInvertible X) :
    Module.finrank k (F.obj X) = 1 := by
  obtain ⟨Y, ⟨e⟩, _⟩ := h
  have eq := (F.mapIso e).toLinearEquiv.finrank_eq.trans J.finrank_unit
  rw [J.finrank_tensor] at eq
  exact Nat.eq_one_of_dvd_one ⟨_, eq.symm⟩

include J in
/-- A quasi-fiber functor gives equal dimensions to an object and its dual,
without any requirement that the functor preserve exact pairings. -/
theorem finrank_dual [MonoidalPreadditive C] [RingCategory k C] [RightRigidCategory C]
    [Finite (SimpleClass C)] (X : C) :
    Module.finrank k (F.obj (Xᘁ : C)) = Module.finrank k (F.obj X) := by
  let := Fintype.ofFinite (SimpleClass C)
  apply Nat.cast_injective (R := ℝ)
  rw [J.finrank_eq_fpDim, J.finrank_eq_fpDim, fpDim_dual k X]

end QuasiFiberStructure

/-- An integral category's regular projective is self-dual. The multiplicity
of each indecomposable projective stays unchanged upon dualization. -/
theorem SimpleProjectiveCovers.integralRegularObject_selfDual
    (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{w} C]
    [FiniteTensorCategory k C] [Finite (SimpleClass C)]
    (P : SimpleProjectiveCovers C) (h : P.IsIntegral k) :
    Nonempty (P.integralRegularObject k h ≅ (P.integralRegularObject k h)ᘁ) := by
  let R := P.integralRegularObject k h
  let F := P.integralFiber k h
  let J := P.integralQuasiFiber k h
  obtain ⟨D, hD⟩ := exists_distinguishedObject k C
  have := projective_dual R
  apply projective_iso_of_finrank_hom_simple k R (Rᘁ : C)
  intro i
  rw [hD.finrank_hom_dual k R i.rep]
  change Module.finrank k (F.obj i.rep) = Module.finrank k (F.obj (D ⊗ (i.repᘁ : C)))
  rw [J.finrank_tensor, J.finrank_of_invertible (hD.isTensorInvertible k), one_mul, J.finrank_dual]

end CatLib
