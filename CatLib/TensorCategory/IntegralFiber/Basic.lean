/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:00:46 +08:00
-/
module

public import CatLib.TensorCategory.IntegralFiber.Dimension
public import CatLib.TensorCategory.IntegralFiber.Lift
public import CatLib.TensorCategory.IntegralComparison
public import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessDimension

/-! # Integral finite tensor categories admit quasi-fiber functors (EGNO 6.1.14)

The regular projective represents an exact faithful functor. Lift a basis
of each tensor product fiber along the tensor product of the two projective
covers. The resulting natural comparison is invertible on pairs of simples,
so exactness extends invertibility to all pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.SimpleProjectiveCovers
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w u
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{w} C]
    [FiniteTensorCategory k C] (P : SimpleProjectiveCovers C) (h : P.IsIntegral k)

section Construction
variable [Finite (SimpleClass C)]
local notation "Q" => P.integralRegularObject k h

/-- The simultaneous lift of all simple-pair basis vectors. -/
def integralComparisonMap : Q ⟶ Q ⊗ Q :=
  P.liftTensorBasis k (fun i => (h i).choose) (P.integralPairBasis k h)

/-- A quasi-fiber structure on Hom(P, −) for the integral regular projective P.
No choices of bases are required from the caller. -/
def integralQuasiFiber : QuasiFiberStructure k (P.integralFiber k h) where
  base := P.integralFiberBase k h
  unitIso := P.integralFiberUnitIso k h
  tensorIso :=
    let d := fun i => (h i).choose
    let hs := split_of_isAlgClosed C k
    integralTensorIso k Q (P.integralFiberBase k h) (P.integralComparisonMap k h) d
      (P.coverBasis d k hs) (P.integralPairBasis k h)
      (P.liftTensorBasis_coverBasis k d (P.integralPairBasis k h) hs)

/-- On pure tensors the quasi-tensor comparison is precomposition with the lift. -/
theorem integralQuasiFiber_apply {X Y : C} (f : Q ⟶ X) (g : Q ⟶ Y) :
    ((P.integralQuasiFiber k h).tensorIso.hom.app (X, Y)).hom (f ⊗ₜ[k] g) =
      P.integralComparisonMap k h ≫ (f ⊗ₘ g) := rfl

end Construction

include h in
theorem exists_quasiFiber :
    ∃ F : C ⥤ ModuleCat.{w} k, Nonempty (QuasiFiberStructure k F) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact ⟨P.integralFiber k h, ⟨P.integralQuasiFiber k h⟩⟩

/-- The quasi-fiber criterion in the proof of EGNO 6.1.14, with no assumption
of semisimplicity and no restriction on the characteristic. -/
theorem isIntegral_iff_exists_quasiFiber :
    P.IsIntegral k ↔ ∃ F : C ⥤ ModuleCat.{w} k, Nonempty (QuasiFiberStructure k F) := by
  refine ⟨P.exists_quasiFiber k, ?_⟩
  rintro ⟨F, ⟨J⟩⟩ i
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  refine ⟨Module.finrank k (F.obj i.rep), ?_⟩
  rw [P.fpDim_eq_dimensionCharacter k]
  exact (J.finrank_eq_fpDim i.rep).symm

end CatLib.SimpleProjectiveCovers
