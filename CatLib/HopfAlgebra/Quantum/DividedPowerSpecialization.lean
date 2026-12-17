/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:56:56 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerLocalization

/-! # The coproduct on Lusztig's specialization in characteristic zero

Any integral lift of the generic coproduct gives the same answer after
specialization. This yields an algebra map on the entire specialization,
including divided powers at orders with vanishing quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset TensorProduct
open Algebra.TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => Specialized D
local notation "B" => (Specialized D ⊗[k] Specialized D)

def tensorSquare {R A : Type*} [Semiring R] [Semiring A] [Algebra Coeff R] [Algebra k A]
    (q : kˣ) (g : R →+* A) (h : ∀ c x, g (c • x) = eval q c • g x) :
    (R ⊗[Coeff] R) →+* (A ⊗[k] A) :=
  letI := Algebra.compHom (A ⊗[k] A) (eval q)
  letI : IsScalarTower Coeff Coeff (A ⊗[k] A) := ⟨fun r s x => mul_smul r s x⟩
  let side (f : A →ₐ[k] A ⊗[k] A) : R →ₐ[Coeff] A ⊗[k] A :=
    AlgHom.mk' (f.toRingHom.comp g) (fun c x => by
      change f (g (c • x)) = eval q c • f (g x)
      rw [h, map_smul])
  let f : R ⊗[Coeff] R →ₐ[Coeff] A ⊗[k] A :=
    Algebra.TensorProduct.lift (side includeLeft) (side includeRight) (fun x y => by
      change Commute (g x ⊗ₜ[k] (1 : A)) ((1 : A) ⊗ₜ[k] g y)
      simp [Commute, SemiconjBy, tmul_mul_tmul])
  f.toRingHom

/-- Specialize the two factors of the integral tensor product. -/
def specializeTensor : (integral D ⊗[Coeff] integral D) →+* B :=
  tensorSquare (R := integral D) (A := S) D.q (specialize D) (specialize_smul D)

@[simp] theorem specializeTensor_tmul (x y : integral D) :
    specializeTensor D (x ⊗ₜ[Coeff] y) = specialize D x ⊗ₜ[k] specialize D y := by
  change (specialize D x ⊗ₜ[k] (1 : S)) * ((1 : S) ⊗ₜ[k] specialize D y) = _
  rw [tmul_mul_tmul, mul_one, one_mul]

theorem specializeTensor_smul (c : Coeff) (z : integral D ⊗[Coeff] integral D) :
    specializeTensor D (c • z) = eval D.q c • specializeTensor D z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [smul_tmul', specializeTensor_tmul, specialize_smul, specializeTensor_tmul, smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable [CharZero k]

/-- In characteristic zero specializing kills the ambiguity in the tensor lift. -/
theorem specializeTensor_eq {x y : integral D ⊗[Coeff] integral D}
    (h : tensorMap D x = tensorMap D y) : specializeTensor D x = specializeTensor D y := by
  obtain ⟨n,hn,he⟩ := tensorMap_torsion D x y h
  have e := congrArg (specializeTensor D) he
  rw [specializeTensor_smul, specializeTensor_smul, map_intCast] at e
  exact smul_right_injective _ (Int.cast_ne_zero.mpr hn) e

/-- Choose a tensor representative of the generic coproduct, then specialize. -/
def deltaOnIntegral (x : integral D) : B :=
  specializeTensor D (coproduct_integral D x).choose

theorem deltaOnIntegral_eq (x : integral D) (z : integral D ⊗[Coeff] integral D)
    (h : tensorMap D z = coproduct (generic D) x.val) :
    deltaOnIntegral D x = specializeTensor D z :=
  specializeTensor_eq D ((coproduct_integral D x).choose_spec.trans h.symm)

/-- Algebra homomorphism on the integral form with values in specialized tensors. -/
def deltaIntegralHom : integral D →+* B where
  toFun := deltaOnIntegral D
  map_zero' := (deltaOnIntegral_eq D 0 0 (by simp)).trans (map_zero _)
  map_one' := (deltaOnIntegral_eq D 1 1 (by simp)).trans (map_one _)
  map_add' x y := by
    unfold deltaOnIntegral
    rw [← map_add]
    apply specializeTensor_eq
    rw [map_add]
    exact (coproduct_integral D (x+y)).choose_spec.trans <|
      (map_add (coproduct (generic D)) x.val y.val).trans <|
        congrArg₂ (· + ·) (coproduct_integral D x).choose_spec.symm
          (coproduct_integral D y).choose_spec.symm
  map_mul' x y := by
    unfold deltaOnIntegral
    rw [← map_mul]
    apply specializeTensor_eq
    rw [map_mul]
    exact (coproduct_integral D (x*y)).choose_spec.trans <|
      (map_mul (coproduct (generic D)) x.val y.val).trans <|
        congrArg₂ (· * ·) (coproduct_integral D x).choose_spec.symm
          (coproduct_integral D y).choose_spec.symm

theorem deltaIntegral_smul (c : Coeff) (x : integral D) :
    deltaIntegralHom D (c • x) = eval D.q c • deltaIntegralHom D x := by
  change deltaOnIntegral D (c • x) = eval D.q c • specializeTensor D _
  rw [← specializeTensor_smul]
  apply deltaOnIntegral_eq
  rw [map_smul]
  exact (congrArg (c • ·) (coproduct_integral D x).choose_spec).trans
    (map_smul ((coproduct (generic D)).restrictScalars Coeff) c x.val).symm

/-- The specialized divided-power coproduct in characteristic zero. -/
def specializedCoproduct : S →ₐ[k] B :=
  letI := (eval D.q).toAlgebra
  letI := Algebra.compHom B (eval D.q)
  liftEquiv D B (AlgHom.mk' (deltaIntegralHom D) (deltaIntegral_smul D))

theorem specializedCoproduct_apply (x : integral D) :
    specializedCoproduct D (specialize D x) = deltaOnIntegral D x := by
  let := (eval D.q).toAlgebra
  let := Algebra.compHom B (eval D.q)
  let : IsScalarTower Coeff k B := IsScalarTower.of_algebraMap_eq' rfl
  let f : integral D →ₐ[Coeff] B := AlgHom.mk' (deltaIntegralHom D) (deltaIntegral_smul D)
  exact (AlgHom.liftEquiv_tmul f (1 : k) x).trans (one_smul _ _)

theorem specializedCoproduct_torus (i : ι) :
    specializedCoproduct D (specialize D (torus D i)) =
      specialize D (torus D i) ⊗ₜ[k] specialize D (torus D i) := by
  rw [specializedCoproduct_apply, ← specializeTensor_tmul]
  exact deltaOnIntegral_eq D _ _ ((tensorMap_tmul D (torus D i) (torus D i)).trans
    (coproduct_gen (generic D) (.K i)).symm)

theorem specializedCoproduct_torusInv (i : ι) :
    specializedCoproduct D (specialize D (torusInv D i)) =
      specialize D (torusInv D i) ⊗ₜ[k] specialize D (torusInv D i) := by
  rw [specializedCoproduct_apply, ← specializeTensor_tmul]
  exact deltaOnIntegral_eq D _ _ ((tensorMap_tmul D (torusInv D i) (torusInv D i)).trans
    (coproduct_gen (generic D) (.Kinv i)).symm)

theorem specializedCoproduct_dp (s : Half) (i : ι) (n : ℕ) :
    specializedCoproduct D (dp D s i n) =
      ∑ r ∈ range (n+1), weight (D.param i) (-(r : ℤ) * ((n : ℤ)-r)) •
        specializeTensor D (tensorTerm D s i r (n-r)) := by
  rw [dp, specializedCoproduct_apply, deltaOnIntegral_eq D _ _ (tensorMap_deltaPower D s i n),
    deltaPower, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [specializeTensor_smul, map_local_weight _ _ (eval_weight _)]
  rfl

end CatLib.QuantumGroup.Lusztig
