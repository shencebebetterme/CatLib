/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:47:01 +08:00
-/
module

public import CatLib.FusionRing.BrauerCriterion
public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.FusionTensorPowers

/-! # Burciu's Burnside–Brauer theorem

For any object with trivial character kernel, each simple embeds in a
power of degree below the rank. An arbitrary object embeds in a finite
direct sum of such powers, allowing repeated exponents.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k

theorem fusionObjectClass_power (X : C) (n : ℕ) :
    fusionObjectClass k (tensorPowerObject X n) = fusionObjectClass k X ^ n := by
  induction n with
  | zero =>
    change fusionObjectClass k (𝟙_ C) = _
    rw [← fusionObjectClass_iso k (fusionUnitClassRepIso k), fusionObjectClass_rep,
      fusionClassBasis_unit, pow_zero]
  | succ n ih => rw [tensorPowerObject, fusionObjectClass_tensor, ih, pow_succ']

/-- Occurrence of a simple in a tensor power as a nonzero coordinate. -/
theorem tensorPower_coeff_iff (X : C) (i : SimpleClass C) (n : ℕ) :
    (B).basis.repr (fusionObjectClass k X ^ n) i ≠ 0 ↔
      ∃ f : i.rep ⟶ tensorPowerObject X n, f ≠ 0 := by
  rw [← fusionObjectClass_power, fusionObjectClass_coord, Ne, Int.natCast_eq_zero,
    ← Module.finrank_pos_iff_exists_ne_zero (R := k), Nat.pos_iff_ne_zero]

/-- Commutativity of the fusion rules extends by bilinearity. -/
theorem fusionMatrixAlgebra_comm
    (comm : ∀ i j : SimpleClass C, fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) (a b : fusionMatrixAlgebra (C := C) k) :
    a * b = b * a := by
  let e := fusionClassBasis (C := C) k
  calc
    _ = (∑ i, e.repr a i • e i) * ∑ j, e.repr b j • e j := by rw [e.sum_repr, e.sum_repr]
    _ = (∑ j, e.repr b j • e j) * ∑ i, e.repr a i • e i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, e, comm i j, smul_comm (e.repr b j) (e.repr a i)]
    _ = _ := by rw [e.sum_repr, e.sum_repr]

/-- Definition 3.7. The Frobenius–Perron value of X singles out the
dimension character among the complex ring characters. -/
def HasTrivialCharacterKernel (X : C) : Prop :=
  (B).HasTrivialCharacterKernel (fusionObjectClass k X)

namespace HasTrivialCharacterKernel
variable (comm : ∀ i j : SimpleClass C, fusionClassBasis k i * fusionClassBasis k j =
    fusionClassBasis k j * fusionClassBasis k i)
    {X : C} (h : HasTrivialCharacterKernel k X)
include comm h

/-- Theorem 3.9, with an explicit bound and a monomorphism. -/
theorem simple_power (Y : C) [Simple Y] :
    ∃ n : ℕ, n < Fintype.card (SimpleClass C) ∧ ∃ f : Y ⟶ tensorPowerObject X n, Mono f := by
  obtain ⟨n, hn, coeff⟩ := (B).exists_power_of_trivial_kernel (fusionBasedRingData_isFusion k).2
    (fusionMatrixAlgebra_comm k comm) _ h (SimpleClass.of Y)
  obtain ⟨f, hf⟩ := (tensorPower_coeff_iff k X _ n).mp coeff
  let := mono_of_nonzero_from_simple hf
  exact ⟨n, hn, (SimpleClass.repOfIso Y).inv ≫ f, inferInstance⟩

/-- A single sum of powers suffices for each object. -/
theorem embeds_sum (Y : C) :
    ∃ (m : ℕ) (p : Fin m → ℕ), (∀ j, p j < Fintype.card (SimpleClass C)) ∧
      ∃ f : Y ⟶ ⨁ (fun j => tensorPowerObject X (p j)), Mono f := by
  obtain ⟨m, v, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) Y).exists_rep_decomposition
  choose p hp f hf using fun j => h.simple_power k comm (v j).rep
  exact ⟨m, p, hp, e.hom ≫ biproduct.map f, inferInstance⟩

/-- Trivial kernel implies faithfulness in the tensor-subcategory sense. -/
theorem tensorGenerator : IsTensorGenerator X := by
  let P := tensorSerreClosure (fun Y => Y = X)
  have t : IsTensorSubcategory P := tensorSerreClosure_isTensor _
  have pow (n : ℕ) : P (tensorPowerObject X n) := by
    induction n with
    | zero => exact t.unit
    | succ n ih => exact t.tensor (fun _ _ _ gen => gen _ rfl) ih
  apply top_unique
  intro Y _
  apply (t.iff_support k Y).mpr
  intro i _
  obtain ⟨n, _, f, _⟩ := h.simple_power k comm i.rep
  exact t.of_mono f (pow n)

end HasTrivialCharacterKernel
end CatLib
