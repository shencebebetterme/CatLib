/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:19:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineNormalization
public import CatLib.FusionCategory.Frobenius.NormalExtension
public import CatLib.FusionCategory.Frobenius.ColoredCoordinates

/-! # The ordered roots over the generic point

The universal monic factors split in the separable closure, and their
roots lie in the integral closure. We retain the order within each
color as part of the marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]

abbrev Base (w : Fin n → I) (k : Type) [Field k] := MvPolynomial (Coord w) k
abbrev Ordered (n : ℕ) (k : Type) [Field k] := MvPolynomial (Fin n) k

theorem divisor_ne_zero (w : Fin n → I) (k : Type) [Field k] : divisor w k ≠ 0 := by
  let u := Infinite.natEmbedding (AlgebraicClosure k)
  let z : Fin n → AlgebraicClosure k := fun i => u i.val
  have inj : Function.Injective z := fun _ _ h => Fin.ext (u.injective h)
  exact fun h => (distinct w z (k := k)).mpr inj (by rw [h,map_zero])

/-- Order the roots in a separably closed field over the generic point. -/
theorem generic_tuple [IsSepClosed L] (u : Base w k →+* L) (hu : Function.Injective u) :
    ∃ z : Fin n → L, Function.Injective z ∧ encode w z = u ∘ X := by
  let := (u.comp C).toAlgebra
  let x := u ∘ X
  have e : (aeval (R := k) x).toRingHom = u := by
    apply ringHom_ext
    · intro a
      change aeval x (C a) = _
      rw [aeval_C]
      rfl
    intro i
    exact aeval_X x i
  have nz : aeval x (divisor w k) ≠ 0 := by
    change (aeval x).toRingHom _ ≠ 0
    rw [e]
    exact (map_ne_zero_iff u hu).mpr (divisor_ne_zero w k)
  have sep := (mem w x).mp nz
  exact lift_of_splits w sep fun b => IsSepClosed.splits_of_separable _
    (sep.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)))

theorem integral_tuple [Algebra (Base w k) L] (z : Fin n → L)
    (e : encode w z = algebraMap (Base w k) L ∘ X) (i : Fin n) : IsIntegral (Base w k) (z i) := by
  refine ⟨product w X,product_monic _ _,?_⟩
  rw [Polynomial.eval₂_eq_eval_map,product_map,
    ← show encode w z = fun i => algebraMap (Base w k) L (X i) from e,
    product_encode,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- An ordered tuple in the integral closure. -/
structure RootFrame (P : NormalExtension (Base w k)) where
  root : Fin n → P.S
  injective : Function.Injective root
  coefficients : encode w root = algebraMap (Base w k) P.S ∘ X

theorem frame_exists (w : Fin n → I) (k : Type) [Field k] :
    Nonempty (RootFrame (generic (Base w k))) := by
  let R := Base w k
  have inj : Function.Injective (algebraMap R (Sep R)) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) (Sep R)]
    exact (algebraMap (FractionRing R) (Sep R)).injective.comp (IsFractionRing.injective R (FractionRing R))
  obtain ⟨z,hz,e⟩ := generic_tuple (w := w) (algebraMap R (Sep R)) inj
  let y : Fin n → LiftRing R := fun i => ⟨z i,integral_tuple z e i⟩
  have E : encode w y = algebraMap R (LiftRing R) ∘ X := by
    let p := (integralClosure R (Sep R)).val.toRingHom
    funext i
    apply Subtype.ext
    exact (congrFun (encode_map w y p) i).symm.trans (congrFun e i)
  exact ⟨y,fun i j h => hz (congrArg Subtype.val h),E⟩

end CatLib.Frobenius.External.Companion.ColoredCoordinates
