/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:01:25 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.FreePower

/-! # Hochschild cochains as the free module bar complex
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
local notation "U" => forgetFinite k H
open AugmentedHochschild MatrixCoefficient
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
variable (ε : H →ₐ[k] k)
local notation "a₀" => freeFiniteAdjunction k H
local notation "T" => Adjunction.toMonad (a₀)
local notation "K" => characterModule k H ε
local notation "M" => CategoryTheory.Functor.obj (Monad.comparison (a₀)) (K)
local notation "P" => MonadBar.term (T) (Monad.Algebra.A (M))
local notation "A" => algebraObject k H
local notation "V" => ModuleCat.of k H
local notation "Q" => InternalHochschild.power (C := ModuleCat k) (A)
local notation "W" => ModuleCat.of k k

/-- Evaluating the sum of all faces except the first one. The very last
face applies the character to the final input. -/
theorem free_tail_pure (n : ℕ) (f : (P n).obj →ₗ[k] k) (w : Fin (n+1) → H) :
    f ((MonadBar.tail (T) (M) n).hom.hom (pureBar k H ε (n+1) w)) =
      internalFaces (· * ·) n (fun v => f (pureBar k H ε n v)) w +
        ((-1 : ℤ)^n) • (ε (w (Fin.last n)) * f (pureBar k H ε n (w ∘ Fin.castSucc))) := by
  induction n with
  | zero =>
    change (show k →ₗ[k] k from f) (ε (w 0) * 1) =
      0 + ((-1 : ℤ)^0) • (ε (w 0) * (show k →ₗ[k] k from f) 1)
    rw [pow_zero, one_smul, zero_add (ε (w 0) * _), ← smul_eq_mul, map_smul, smul_eq_mul]
  | succ n ih =>
    let v := w ∘ Fin.succ
    let g := f.comp (TensorProduct.mk k H (P n).obj (w 0))
    change f (((w 0 * w 1) ⊗ₜ[k] pureBar k H ε n (v ∘ Fin.succ)) -
      (w 0 ⊗ₜ[k] (MonadBar.tail (T) (M) n).hom.hom (pureBar k H ε (n+1) v))) = _
    rw [map_sub]
    change _ - g ((MonadBar.tail (T) (M) n).hom.hom (pureBar k H ε (n+1) v)) = _
    rw [ih g v, pow_succ, mul_neg_one, neg_smul, sub_add_eq_sub_sub, sub_eq_add_neg _ (_ • _)]
    simp only [internalFaces, pureBar, Fin.cons_zero, Fin.cons_succ, Function.comp_def]
    rfl

/-- The differential is the augmented Hochschild differential on the nose
in these coordinates. -/
theorem freeCochain_d (n : ℕ) (f : P n ⟶ (M).A) :
    freeCochain k H ε (n+1) (MonadBar.differential (T) (M) (M) n f) =
      InternalHochschild.differential (A) k (trivialBimodule k H ε) n (freeCochain k H ε n f) := by
  apply ModuleCat.hom_ext
  apply purePower_ext (V)
  intro w
  change Fin (n+1) → H at w
  refine (freeCochain_pure k H ε _ _ w).trans (Eq.trans ?_
    (differential_pure ε n (freeCochain k H ε n f) w).symm)
  have h (v : Fin n → H) : (show k from (freeCochain k H ε n f).hom (purePower (V) n v)) =
      (show k from f.hom.hom (pureBar k H ε n v)) := freeCochain_pure k H ε n f v
  simp only [h]
  let g : (P n).obj →ₗ[k] k := f.hom.hom
  change ε (w 0) * g (pureBar k H ε n (w ∘ Fin.succ)) -
    g ((MonadBar.tail (T) (M) n).hom.hom (pureBar k H ε (n+1) w)) = _
  rw [free_tail_pure, sub_add_eq_sub_sub]
  rfl

/-- The monad bar complex, using the free module monad, is the augmented
Hochschild complex with ground field coefficients. -/
def freeHochschildIso :
    MonadBar.complex (T) (M) (M) k ≅ AugmentedHochschild.complex k H ε :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (freeCochain k H ε i).toModuleIso)
    (by
      intro i j h
      change i+1 = j at h
      subst j
      simp only [AugmentedHochschild.complex, InternalHochschild.complex, MonadBar.complex,
        CochainComplex.of_d]
      ext f : 2
      exact (freeCochain_d k H ε i f).symm)

/-- The comonad on finite-dimensional representations computes the
Hochschild complex of any finite-dimensional augmented algebra. -/
def barHochschildIso :
    CatLib.Bar.complex (a₀).counit (K) k (K) ≅ AugmentedHochschild.complex k H ε :=
  CatLib.Bar.reductionIso (a₀) k (K) (K) ≪≫ freeHochschildIso k H ε

end CatLib.FiniteModuleRep
