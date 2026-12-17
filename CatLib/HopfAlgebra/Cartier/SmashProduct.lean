/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:18:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Cartier.NormalForm
public import CatLib.HopfAlgebra.Cartier.Action
public import CatLib.HopfAlgebra.WeightDecomposition
public import CatLib.TensorCategory.Reconstruction.SmallBialgebra
public import CatLib.HopfAlgebra.Transport

/-! # The Cartier–Gabriel–Kostant isomorphism (EGNO 5.10.2)

Mathlib's skew monoid algebra uses coefficients on the left, so the
normal form is a finite sum of xg with x in U(Prim H). The product
uses the conjugation action. The coalgebra transported by the normal
form is identified on each summand with the usual tensor coalgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open Coalgebra SkewMonoidAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
local notation "G" => GroupLike k H
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra k (Bialgebra.primitiveLieSubalgebra k H)
local notation "ιₚ" => Bialgebra.primitiveEnvelopingMap k H
local notation "D" => SkewMonoidAlgebra U G

/-- The homomorphism from the smash product sending x[g] to xg. -/
def smashMap : D →ₐ[k] H :=
  liftNCAlgHom (ιₚ).toAlgHom (GroupLike.valMonoidHom k H) (fun {x g} => action_mul g x)

omit [CharZero k] [IsCocomm k H] in
@[simp] theorem smashMap_single (g : G) (x : U) :
    smashMap k H (single g x) = ιₚ x * g.val :=
  liftNC_single (ιₚ).toAlgHom.toRingHom.toAddMonoidHom (GroupLike.valMonoidHom k H) g x

theorem smashMap_injective : Function.Injective (smashMap k H) :=
  normalForm_injective (smashMap k H).toLinearMap (smashMap_single k H)

variable [IsAlgClosed k]

theorem smashMap_surjective : Function.Surjective (smashMap k H) :=
  normalForm_surjective (smashMap k H).toLinearMap (smashMap_single k H)
    (iSup_weightSpace_eq_top k H)

/-- The algebra isomorphism, before equipping the smash product with its coproduct. -/
def smashAlgEquiv : D ≃ₐ[k] H :=
  AlgEquiv.ofBijective (smashMap k H) ⟨smashMap_injective k H, smashMap_surjective k H⟩

/-- The Hopf structure on the smash product associated to H. -/
scoped instance smashHopfAlgebra : HopfAlgebra k D :=
  letI := transportBialgebra (smashAlgEquiv k H)
  transportHopfAlgebra (transportBialgEquiv (smashAlgEquiv k H))

/-- EGNO 5.10.2. Over an algebraically closed field of characteristic zero,
a cocommutative Hopf algebra is the smash product of its primitives'
enveloping algebra by its grouplikes. -/
def smashEquiv : D ≃ₐc[k] H := transportBialgEquiv (smashAlgEquiv k H)

@[simp] theorem smashEquiv_single (g : G) (x : U) :
    smashEquiv k H (single g x) = ιₚ x * g.val := smashMap_single k H g x

theorem smashEquiv_antipode (z : D) :
    smashEquiv k H (HopfAlgebra.antipode k z) = HopfAlgebra.antipode k (smashEquiv k H z) :=
  (antipode_bialgEquiv _ _).symm

theorem counit_single (g : G) (x : U) : counit (R := k) (single g x) = counit (R := k) x := by
  rw [← CoalgHomClass.counit_comp_apply (smashEquiv k H), smashEquiv_single,
    Bialgebra.counit_mul, CoalgHomClass.counit_comp_apply, g.isGroupLikeElem_val.counit_eq_one,
    mul_one]

/-- The coproduct sends x[g] to the two copies of g decorated by Δx. -/
theorem comul_single (g : G) (x : U) :
    comul (R := k) (single g x) =
      TensorProduct.map (lsingle k g) (lsingle k g) (comul (R := k) x) := by
  let e := smashEquiv k H
  apply (TensorProduct.map_bijective e.toLinearEquiv.bijective e.toLinearEquiv.bijective).injective
  refine (CoalgHomClass.map_comp_comul_apply (smashEquiv k H) (single g x)).trans ?_
  rw [smashEquiv_single, Bialgebra.comul_mul,
    ← CoalgHomClass.map_comp_comul_apply ιₚ x, g.isGroupLikeElem_val.comul_eq_tmul_self]
  generalize comul (R := k) x = z
  induction z with
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg₂ (TensorProduct.tmul k) (smashEquiv_single k H g a).symm
      (smashEquiv_single k H g b).symm
  | add z t hz ht => rw [map_add, add_mul, hz, ht, map_add, map_add]

end CatLib.Cartier
