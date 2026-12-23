/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:23:35 +08:00
-/
module

public import CatLib.Modular.VerlindeOver

/-! # The dimension of the endomorphism space of a product of simples -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C) (hm : r.IsModular k)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ i : L, d i ^ 2

include hm

/-- Four-point Verlinde formula with two dual pairs. The left hand side
counts the actual endomorphisms of the tensor product. -/
theorem product_norm (i j : L) :
    D * (Module.finrank k (i.rep ⊗ j.rep ⟶ i.rep ⊗ j.rep) : k) =
      ∑ a : L, S a i * S a j * (S a (fusionDualClass k i) * S a (fusionDualClass k j)) / (d a)^2 := by
  let n (l : L) := (fusionMultiplicity k i.rep j.rep l.rep : k)
  have norm : (Module.finrank k (i.rep ⊗ j.rep ⟶ i.rep ⊗ j.rep) : k) =
      ∑ l : L, n l * n l := by
    have w := hom_finrank_map_eq_sum_simples k (𝟭 C) (i.rep ⊗ j.rep) (i.rep ⊗ j.rep)
    dsimp only [Functor.id_obj] at w
    rw [w,Nat.cast_sum]
    apply sum_congr rfl
    intro l _
    rw [← simple_hom_finrank_swap k l.rep,Nat.cast_mul]
    rfl
  rw [norm,mul_sum]
  have step (l : L) : D * (n l * n l) =
      ∑ a : L, S a i * S a j * S a (fusionDualClass k l) / d a * n l := by
    rw [← mul_assoc,← sum_mul]
    exact congrArg (· * n l) (categorical_verlinde_over k r hm i j l)
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [← sMatrix_move_dual_over k r hm a]
  rw [sMatrix_product_over k r (fusionDualClass k a),mul_sum,sum_div]
  apply sum_congr rfl
  intro l _
  rw [ribbonSimpleDimension_dual_over]
  have nz := ribbonSimpleDimensionOver_ne_zero k r a
  unfold n
  field_simp

end CatLib.FusionCenter
