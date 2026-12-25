/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:51:08 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Primitives
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.GroupLike
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Gauge
public import CatLib.Algebra.Cosimplicial.Tangent.Equivariance


/-! # The grouplike action on primitive cups

Conjugation by a degree-one stabilizer in the bar complex acts by the
same inner automorphism in both tensor factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "B" => algebra k H
open CatLib.Cosimplicial.Tangent
local notation "hB" => commutative k H
local notation "hU" => one_commutative U k
local notation "P" => skewPrimitive k (1 : H) 1

variable (a : groupLikes k H)

theorem groupLike_diagonal :
    Tangent.diagonal hB (le_refl 1) (unaryCycles k H a) = binaryUnit k H (square k H a.val) := by
  let A := units (B)
  change A.δ 0 (unaryUnit k H a.val) * (A.δ 2 (unaryUnit k H a.val) * 1) = _
  rw [mul_one]
  exact Units.ext (unary_product a.val.val a.val.val)

theorem onCycles_binary (z : Z (B) 2) (w : T₂) (p : z.val = binary k H w) :
    (onCycles hB (le_refl 1) (unaryCycles k H a) z).val =
      binary k H (innerAut k (square k H a.val) w) := by
  rw [onCycles_apply, groupLike_diagonal, p]
  change binary k H (square k H a.val).val * binary k H w *
    binary k H (square k H a.val).inv = _
  rw [inner_apply, map_mul, map_mul]

theorem primitive_conj (b : P) :
    Bialgebra.IsPrimitiveElem k (innerAut k a.val b.val) := by
  have d : Δ a.val.val = a.val.val ⊗ₜ[k] a.val.val := (groupLike_iff _).mp a.property
  have i : Δ a.val.inv = a.val.inv ⊗ₜ[k] a.val.inv :=
    (groupLike_iff a.val⁻¹).mp ((groupLikes k H).inv_mem a.property)
  have p : Δ b.val = 1 ⊗ₜ[k] b.val + b.val ⊗ₜ[k] 1 :=
    (show Bialgebra.IsPrimitiveElem k b.val from b.property).comul_eq_tmul_add_tmul
  apply Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
  change Δ _ = _
  rw [inner_apply, map_mul, map_mul, d, i, p, mul_add, add_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Units.val_inv]

def conjugatePrimitive (b : P) : P := ⟨_, primitive_conj a b⟩

/-- The residual action on a cup of primitives. -/
theorem moves_cup (b c : P) :
    residual hB (le_refl 1) (unaryCycles k H a)
      (cupH (B) rfl (primitiveClasses k H b) (primitiveClasses k H c)) =
      cupH (B) rfl (primitiveClasses k H (conjugatePrimitive a b))
        (primitiveClasses k H (conjugatePrimitive a c)) := by
  have e (t : P) : primitiveClasses k H t = cls (B) 1 (primitiveCycles k H t) := rfl
  simp only [e, cupH_cls, residual_cls]
  apply congrArg (cls (B) _)
  apply Subtype.ext
  rw [onCycles_binary a _ _ (primitive_cup b c), primitive_cup, ← inner_tensor]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar.Residual
