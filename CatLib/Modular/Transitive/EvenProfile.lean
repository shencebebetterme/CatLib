/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:39:22 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenCenter
public import CatLib.Modular.Transitive.Parameter

/-! # Balancing on the even SU(2) fusion table at arbitrary level -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2 ClosedSimpleClasses
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RibbonStructure C} {k : ℕ} {z : ℂ}
local notation "Iₖ" => Fin (k / 2 + 1)
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "d" => ribbonSimpleDimension r
local notation "S" => r.sMatrix ℂ
set_option backward.isDefEq.respectTransparency false
theorem even_balance (e : Iₖ ≃ SimpleClass C) (tab : categoryTable ℂ e = evenTable k)
    (i j : Iₖ) :
    twistScalar ℂ r (e i) * twistScalar ℂ r (e j) * S (e i) (e j) =
      ∑ l : Iₖ, ((evenTable k i j l : ℕ) : ℂ) * twistScalar ℂ r (e l) * d (e l) := by
  rw [sMatrix_balancing_sum,← Equiv.sum_comp e,← tab]
  simp only [categoryTable,ribbonTrace_id_eq_ribbonSimpleDimension]

namespace Profile
variable (P : Profile r k z)
include P

attribute [local instance] numberedEven braidedEven

theorem matrix (i j : Iₖ) : S (P.label i) (P.label j) =
    P.σ (SlTwo.sMatrix k (evenWeight k i) (evenWeight k j) : ℂ) := by
  have nz (l : Iₖ) : twistScalar ℂ r (P.label l) ≠ 0 := by
    rw [P.spin,twist]
    exact (map_ne_zero P.σ).mpr (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ (mul_ne_zero (nz i) (nz j))
  rw [even_balance P.label P.table,EvenRows.matrix,← even_matrix]
  have a := even_balance (r := evenRibbon k) (evenLabels k) (even_categoryTable k) i j
  simp_rw [even_twist,even_dim] at a
  rw [P.spin,P.spin,← map_mul,← map_mul,a,map_sum]
  simp only [P.dim,P.spin,map_mul,map_natCast]

theorem link (i j : Iₖ) : S (P.label i) (P.label j) =
    EvenRows.bracket (P.σ (phase k)) ((2*i.val+1)*(2*j.val+1)) := by
  rw [P.matrix,EvenRows.matrix]
  simp only [EvenRows.bracket,map_div₀,map_sub,map_pow,map_inv₀]

omit [Fintype (SimpleClass C)] in
theorem dimension (i : Iₖ) : d (P.label i) = EvenRows.bracket (P.σ (phase k)) (2*i.val+1) := by
  rw [P.dim,phase_qdim]
  simp only [EvenRows.bracket,map_div₀,map_sub,map_pow,map_inv₀]

omit [Fintype (SimpleClass C)] in
theorem order : IsPrimitiveRoot (P.σ (phase k) ^ 2) (k+2) :=
  (map_pow P.σ (phase k) 2) ▸ (phase_primitive k).map_of_injective P.σ.injective

theorem orbit {m : ℕ} (level : k = 4*m+2) : Moves r ↔ ∃ x : ℕ, m+1 = 2^x :=
  (EvenRows.moves_iff P.label P.order P.dimension P.link).trans (EvenRows.criterion level P.order)

end Profile
end CatLib.Transitive
