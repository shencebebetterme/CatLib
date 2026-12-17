/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:37:49 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.HopfAlgebra.Heisenberg.Multiplication
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Finiteness.Small

/-! # The convolution algebra in the representation category (EGNO 7.9.11)

The right translations of a finite-dimensional bialgebra induce a left
action on its dual. Multiplicativity of the coproduct says precisely that
convolution intertwines the diagonal action. The construction works for
bialgebras in any universe and does not use the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory Coalgebra WithConv
open scoped TensorProduct MonObj
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H]

/-- Right translations act on functionals by `(h • φ)(x) = φ(xh)`. -/
def rightTranslation [Algebra k H] : H →ₐ[k] Module.End k (Module.Dual k H) :=
  AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ (LinearMap.mul k H).flip)
    (by
      ext φ x
      change φ (x * 1) = φ x
      rw [mul_one])
    (fun h g => by
      ext φ x
      change φ (x * (h * g)) = φ (x * h * g)
      rw [mul_assoc])

@[simp] theorem rightTranslation_apply [Algebra k H] (h : H) (φ : Module.Dual k H) (x : H) :
    rightTranslation k H h φ x = φ (x * h) := rfl

variable [Bialgebra k H] [FiniteDimensional k H]

/-- A small representative for the convolution algebra, so that `k` and
`H` need not live in the same universe. -/
local instance smallConv : Small.{u} (WithConv (H →ₗ[k] k)) := by
  let : FiniteDimensional k (WithConv (H →ₗ[k] k)) :=
    Module.Finite.equiv (WithConv.linearEquiv k _).symm
  exact Module.Finite.small k _

/-- A model of the convolution algebra in the universe of the field. -/
abbrev DualCarrier := Shrink.{u} (WithConv (H →ₗ[k] k))

local notation "D" => DualCarrier k H

local instance dualSMulComm : SMulCommClass k D D := Algebra.to_smulCommClass (R := k) (A := D)
local instance dualTower : IsScalarTower k D D := IsScalarTower.right (R := k) (A := D)

/-- The linear identification of the small model with the dual. -/
def dualCarrierEquiv : D ≃ₗ[k] Module.Dual k H :=
  (Shrink.algEquiv k (WithConv (H →ₗ[k] k))).toLinearEquiv.trans (WithConv.linearEquiv k _)

/-- The dual representation with action by right translations. -/
def dualAlgebra : FiniteModuleRep k H where
  V := ModuleCat.of k D
  finite := Module.Finite.equiv (dualCarrierEquiv k H).symm
  ρ := ((dualCarrierEquiv k H).symm.conjAlgEquiv k).toAlgHom.comp (rightTranslation k H)

/-- Identify the underlying space with `H*` independently of the chosen small model. -/
def dualEquiv : (dualAlgebra k H).V ≃ₗ[k] Module.Dual k H := dualCarrierEquiv k H

theorem dualEquiv_action (h : H) (x : (dualAlgebra k H).V) :
    dualEquiv k H ((dualAlgebra k H).ρ h x) =
      (dualEquiv k H x).comp (LinearMap.mulRight k h) :=
  (dualEquiv k H).apply_symm_apply (rightTranslation k H h (dualEquiv k H x))

theorem dualCarrierEquiv_mul (x y : D) :
    dualCarrierEquiv k H (x * y) =
      (toConv (dualCarrierEquiv k H x) * toConv (dualCarrierEquiv k H y)).ofConv :=
  congrArg WithConv.ofConv (map_mul (Shrink.algEquiv k (WithConv (H →ₗ[k] k))) x y)

theorem dualCarrierEquiv_one : dualCarrierEquiv k H 1 = counit (R := k) :=
  congrArg WithConv.ofConv (map_one (Shrink.algEquiv k (WithConv (H →ₗ[k] k))))

theorem dualCarrierEquiv_action (h : H) (x : D) :
    dualCarrierEquiv k H ((dualAlgebra k H).ρ h x) =
      (dualCarrierEquiv k H x).comp (LinearMap.mulRight k h) :=
  dualEquiv_action k H h x

/-- The unit given by the counit intertwines the action. -/
def dualUnit : 𝟙_ (FiniteModuleRep k H) ⟶ dualAlgebra k H where
  hom := ModuleCat.ofHom (Algebra.linearMap k D)
  comm h r := by
    change k at r
    change algebraMap k D (counit (R := k) h * r) =
      (dualAlgebra k H).ρ h (algebraMap k D r)
    apply (dualCarrierEquiv k H).injective
    rw [dualCarrierEquiv_action, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, dualCarrierEquiv_one]
    ext a
    simp [Bialgebra.counit_mul]
    ring

/-- Multiplicativity of the coproduct gives the module-algebra law
on a pure tensor of functionals. -/
theorem dualMul_comm_tmul (h : H) (x y : D) :
    LinearMap.mul' k D ((tensor (dualAlgebra k H) (dualAlgebra k H)).ρ h (x ⊗ₜ[k] y)) =
      (dualAlgebra k H).ρ h (show D from x * y) := by
  apply (dualCarrierEquiv k H).injective
  rw [tensor_ρ_apply_tmul, dualCarrierEquiv_action, dualCarrierEquiv_mul, ← (ℛ k h).eq]
  simp only [map_sum, TensorProduct.map_tmul, eval_apply, LinearMap.mul'_apply,
    dualCarrierEquiv_mul, dualCarrierEquiv_action]
  have hm := congrArg WithConv.ofConv
    (HeisenbergDouble.translate_mul k H h (dualCarrierEquiv k H x) (dualCarrierEquiv k H y) (ℛ k h))
  rw [WithConv.ofConv_sum] at hm
  exact hm.symm

/-- Convolution is a morphism of representations. -/
def dualMul : dualAlgebra k H ⊗ dualAlgebra k H ⟶ dualAlgebra k H where
  hom := ModuleCat.ofHom (LinearMap.mul' k D)
  comm h t := by
    suffices eq : LinearMap.mul' k D ∘ₗ (tensor (dualAlgebra k H) (dualAlgebra k H)).ρ h =
        (dualAlgebra k H).ρ h ∘ₗ LinearMap.mul' k D from LinearMap.congr_fun eq t
    exact TensorProduct.ext' (dualMul_comm_tmul k H h)

/-- The convolution algebra `H*` in `Rep(H)`, with right translations. -/
instance dualMonObj : MonObj (dualAlgebra k H) where
  one := dualUnit k H
  mul := dualMul k H
  one_mul := by
    apply hom_ext
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun (r : k) (x : D) => ?_
    change algebraMap k D r * x = r • x
    exact (Algebra.smul_def r x).symm
  mul_one := by
    apply hom_ext
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun (x : D) (r : k) => ?_
    change x * algebraMap k D r = r • x
    rw [← Algebra.commutes, ← Algebra.smul_def]
  mul_assoc := by
    apply hom_ext
    apply ModuleCat.hom_ext
    refine TensorProduct.ext_threefold fun (x y z : D) => ?_
    exact mul_assoc x y z

/-- Multiplication of two vectors is convolution of the corresponding functionals. -/
theorem dualEquiv_mul (x y : (dualAlgebra k H).V) :
    dualEquiv k H (μ[dualAlgebra k H].hom.hom (x ⊗ₜ[k] y)) =
      (toConv (dualEquiv k H x) * toConv (dualEquiv k H y)).ofConv :=
  dualCarrierEquiv_mul k H x y

/-- The unit of the algebra corresponds to the counit of the bialgebra. -/
theorem dualEquiv_one :
    dualEquiv k H (η[dualAlgebra k H].hom.hom (1 : k)) = counit (R := k) := by
  change dualCarrierEquiv k H (algebraMap k D 1) = _
  rw [map_one, dualCarrierEquiv_one]

end CatLib.FiniteModuleRep
