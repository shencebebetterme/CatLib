/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:42:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Bicharacter
public import CatLib.HopfAlgebra.QuasiRep.CoordinateGauge
public import CatLib.GroupTheory.AssociatorCoboundary

/-! # Subgroup restriction and twists in ordinary group coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open TensorProduct TensorLeg QuasiBialgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
local notation "A" => G → k
local notation "T₂" => (G → k) ⊗[k] (G → k)

/-- Restrict functions along a subgroup inclusion. -/
def restrictSubgroup (k : Type u) [Field k] (H : Subgroup G) :
    (G → k) →ₐc[k] (H → k) := by
  let e : (G → k) →ₐ[k] (H → k) := AlgHom.pi fun h => Pi.evalAlgHom k (fun _ : G => k) h.val
  refine BialgHom.ofAlgHom e (AlgHom.ext fun _ => rfl) (AlgHom.ext fun a => ?_)
  change TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (R:=k) a) = Coalgebra.comul (e a)
  apply eval₂_ext
  intro x y
  have q (t : (G → k) ⊗[k] (G → k)) :
      eval₂ k x y (TensorProduct.map e.toLinearMap e.toLinearMap t) = eval₂ k x.val y.val t := by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ p q => simp only [map_add,p,q]
  rw [q]
  exact (comul_apply a _ _).trans (comul_apply (e a) x y).symm

theorem restrictSubgroup_surjective (k : Type u) [Field k] (H : Subgroup G) :
    Function.Surjective (restrictSubgroup k H) := by
  intro a
  refine ⟨Function.extend (Subtype.val : H → G) a 0,?_⟩
  funext h
  exact Subtype.val_injective.extend_apply a 0 h

variable (ψ : G → G → kˣ)

def cochainUnit : T₂ˣ where
  val := functionTensor fun x y => ↑(ψ x y)
  inv := functionTensor fun x y => ↑(ψ x y)⁻¹
  val_inv := by apply eval₂_ext; intro x y; simp
  inv_val := by apply eval₂_ext; intro x y; simp

omit [Group G] in
@[simp] theorem eval_cochain (x y : G) : eval₂ k x y (cochainUnit ψ).val = ↑(ψ x y) :=
  eval₂_functionTensor (k:=k) (fun a b => ↑(ψ a b)) x y

omit [Group G] in
@[simp] theorem eval_cochain_inv (x y : G) : eval₂ k x y ((cochainUnit ψ)⁻¹).val = ↑(ψ x y)⁻¹ :=
  eval₂_functionTensor (k:=k) (fun a b => ↑(ψ a b)⁻¹) x y

variable (l : ∀ g, ψ 1 g = 1) (r : ∀ g, ψ g 1 = 1)
include l r in
def cochainTwist : (ofBialgebra k (A)).Twist where
  J := (cochainUnit ψ)⁻¹
  counit_left := by
    change TensorProduct.lid k (A) ((Coalgebra.counit (R:=k)).rTensor (A) _) = _
    ext x
    simp [eval_counit_left,l]
  counit_right := by
    change TensorProduct.rid k (A) ((Coalgebra.counit (R:=k)).lTensor (A) _) = _
    ext x
    simp [eval_counit_right,r]

theorem cochain_boundary (d : ∀ x y z, associatorCoboundary ψ x y z = 1) :
    CoordinateCocycle.boundary (cochainTwist ψ l r).J⁻¹ = 1 := by
  change CoordinateCocycle.boundary ((cochainUnit ψ)⁻¹)⁻¹ = 1
  rw [inv_inv,CoordinateCocycle.boundary,div_eq_one]
  apply Units.ext
  apply eval₃_ext
  intro x y z
  let c := (cochainUnit ψ).val
  change eval₃ k x y z (lastTwo c * deltaLast (Bialgebra.comulAlgHom k (A)) c) =
    eval₃ k x y z (TensorLeg.deltaFirst (Bialgebra.comulAlgHom k (A)) c * firstTwo c)
  simp only [c,map_mul,eval₃_lastTwo,eval₃_deltaLast,eval₃_deltaFirst,
    eval₃_firstTwo,eval_cochain]
  exact congrArg Units.val (div_eq_one.mp (d x y z))

end CatLib.FiniteFunctions
