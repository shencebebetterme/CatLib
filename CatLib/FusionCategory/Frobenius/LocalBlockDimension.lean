/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:44:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockDimensionSum
public import CatLib.FusionCategory.Frobenius.LocalBlockTraceMatrix

/-! # Equality of categorical dimensions in connected multifusion blocks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter
variable [Simple U] [Simple V]

private theorem contract_weight {a b x y c s t d e : ℂ}
    (hn : a ≠ 0) (hc : c ≠ 0) (hb : x * a = y * b) (h : a * t = b * s)
    (hd : c * d = x * s) (he : c * e = y * t) : d = e := by
  apply mul_left_cancel₀ hc
  apply mul_left_cancel₀ hn
  rw [hd, he, ← mul_assoc, mul_comm a x, hb, mul_assoc, ← h, mul_left_comm y]

/-- Equality of dimensions along a column, from signed reciprocity for
a single simple object joining the two rows. -/
theorem dimension_right (i : SimpleClass A) (hi : block u v i.rep) :
    blockDimension ℂ u v = blockDimension ℂ v v := by
  let := SimpleClass.fintype ℂ A
  obtain ⟨l,p,good⟩ := exists_balanced_functional (C := A) ℂ
  have hn : degree u p i ≠ 0 := left_ne_zero_of_mul
    ((norm_eq_mul u v p i) ▸ blockNorm_ne_zero ℂ u v hi :
      degree u p i * reverseDegree v p i ≠ 0)
  exact contract_weight hn (weight_ne_zero u v l p good hi)
    (degree_balance u v l p good hi) (compare_squares u v v l p good hi)
    (weighted_dimension u v l p good) (weighted_dimension v v l p good)

/-- Formula (9.3) in block notation. Only the specified component
needs to be nonzero, even in a disconnected multifusion category. -/
theorem dimension_eq (i : SimpleClass A) (hi : block u v i.rep) :
    blockDimension ℂ u u = blockDimension ℂ u v ∧
    blockDimension ℂ u v = blockDimension ℂ v v := by
  let := simple_rightDual ℂ i.rep
  have h : block v u (SimpleClass.of (i.repᘁ : A)).rep :=
    block_of_retract v u (Retract.ofIso (SimpleClass.repOfIso (i.repᘁ : A)))
      ⟨dual_row v hi.2,dual_column u hi.1⟩
  exact ⟨(dimension_right v u _ h).symm.trans (dimension_opposite v u),
    dimension_right u v i hi⟩

end CatLib.Frobenius.LocalBlock
