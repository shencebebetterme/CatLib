/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:51:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Primitives


/-! # Alternation detects additive two-classes of a cocommutative bialgebra

Alternation kills every boundary without dividing by two. This also
works when the ground ring has 2-torsion.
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

variable (k H) in
/-- Antisymmetrize the two tensor factors. -/
def alternating : (B).obj ⦋2⦌ →ₗ[k] T₂ :=
  (LinearMap.id - (TensorProduct.comm k H H).toLinearMap).comp
    (binary k H).symm.toLinearMap

theorem alternating_binary (w : T₂) :
    alternating k H (binary k H w) = w - TensorProduct.comm k H H w :=
  congrArg (fun z => z - TensorProduct.comm k H H z) ((binary k H).symm_apply_apply w)

variable [Coalgebra.IsCocomm k H]

theorem alternating_d (a : (B).obj ⦋1⦌) : alternating k H (d (B) 1 a) = 0 := by
  obtain ⟨z,rfl⟩ := (unary k H).surjective a
  rw [d_one, unary_zero, unary_one, unary_two, map_sub, map_add, alternating_binary,
    alternating_binary, alternating_binary, comm_comul, TensorProduct.comm_tmul,
    TensorProduct.comm_tmul]
  abel

variable (k H) in
/-- Alternation descends to degree-two cohomology. -/
def alternate : Tangent.H (B) 2 →ₗ[k] T₂ :=
  (cls (B) 2).liftOfSurjective (cls_surjective (B) 2)
    ⟨(alternating k H).comp (Z (B) 2).subtype, by
      intro x hx
      obtain ⟨a,e⟩ := (cls_succ (B) 1 x).mp hx
      change alternating k H x.val = 0
      rw [← e, alternating_d]⟩

theorem alternate_cls (x : Z (B) 2) :
    alternate k H (cls (B) 2 x) = alternating k H x.val := by
  rw [alternate, LinearMap.equivOfSurjective_apply]
  rfl

theorem alternate_cup (a b : P) :
    alternate k H (cupH (B) rfl (primitiveClasses k H a) (primitiveClasses k H b)) =
      a.val ⊗ₜ[k] b.val - b.val ⊗ₜ[k] a.val := by
  have e (t : P) : primitiveClasses k H t = cls (B) 1 (primitiveCycles k H t) := rfl
  rw [e, e, cupH_cls, alternate_cls, primitive_cup, alternating_binary, TensorProduct.comm_tmul]

end CatLib.ModuleObjects.Diagonal.Bar.Residual
