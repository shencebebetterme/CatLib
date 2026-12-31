/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:12:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedOrders
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # The translated power expansion in a separable extension of a line -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Polynomial IntermediateField
variable {K E B W : Type} [Field K] [Field E] [Algebra K E] {p n : ℕ}
    {x : E} {b : B → K}

/-- Once the coordinate and all p-th powers generate the field,
only the powers of the coordinate strictly below p are needed. -/
theorem expansion_of_generation (p : ℕ) [Fact p.Prime] [CharP E p]
    (gen : ∀ A : Subfield E, x ∈ A → (∀ y : E, y^p ∈ A) → ∀ y : E, y ∈ A)
    (z : E) : ∃ f : Fin p → E, expand x f = z := by
  let F := (_root_.frobenius E p).fieldRange
  have xp : x^p ∈ F := ⟨x,rfl⟩
  let a : F := ⟨x^p,xp⟩
  let q := X^p - C a
  have m : q.Monic := monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have e : aeval x q = 0 := by
    rw [show q = X^p - C a from rfl,map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have h : IsIntegral F x := ⟨q,m,e⟩
  let A := adjoin F {x}
  have l := gen A.toSubfield (mem_adjoin_simple_self _ _) (fun y =>
    A.algebraMap_mem (⟨y^p,y,rfl⟩ : F)) z
  obtain ⟨g,d,r⟩ := (adjoin.powerBasis h).exists_eq_aeval (⟨z,l⟩ : A)
  rw [adjoin.powerBasis_gen] at r
  have val : z = aeval x g := by
    exact (congrArg A.val r).trans (aeval_algHom_apply A.val (AdjoinSimple.gen F x) g).symm
  have deg : g.natDegree < p := by
    rw [adjoin.powerBasis_dim] at d
    apply d.trans_le
    have := minpoly.min F x m e
    rw [show q = X^p - C a from rfl,degree_X_pow_sub_C (Fact.out : p.Prime).pos a] at this
    exact natDegree_le_of_degree_le this
  choose f hf using fun i : Fin p => RingHom.mem_fieldRange.mp (g.coeff i).property
  refine ⟨f,?_⟩
  rw [val,aeval_eq_sum_range' deg,Finset.sum_range,expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,mul_comm]
  exact congrArg (· * x^(i : ℕ)) (hf i)

theorem power_expansion (p : ℕ) [Fact p.Prime] [CharP E p] [CharP K p] [PerfectRing K p]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] (c : K) (z : E) :
    ∃ f : Fin p → E, expand (shift (algebraMap (RatFunc K) E RatFunc.X) c) f = z := by
  apply expansion_of_generation
  intro A hx hpow
  have k (y : K) : algebraMap K E y ∈ A := by
    obtain ⟨a,rfl⟩ := (frobeniusEquiv K p).surjective y
    change algebraMap K E (a^p) ∈ A
    rw [map_pow]
    exact hpow _
  have ax : algebraMap (RatFunc K) E RatFunc.X ∈ A :=
    by simpa [shift] using A.add_mem hx (k c)
  have poly (f : Polynomial K) : algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) f) ∈ A := by
    induction f using Polynomial.induction_on' with
    | add f g u v => rw [map_add,map_add]; exact A.add_mem u v
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X,
        RatFunc.algebraMap_C,map_mul,map_pow]
      apply A.mul_mem _ (A.pow_mem ax _)
      exact (IsScalarTower.algebraMap_apply K (RatFunc K) E a) ▸ k a
  have all (y) : algebraMap (RatFunc K) E y ∈ A := by
    induction y using RatFunc.induction_on with
    | f g t _ => rw [map_div₀]; exact A.div_mem (poly g) (poly t)
  let := ((algebraMap (RatFunc K) E).codRestrict A all).toAlgebra
  have : IsScalarTower (RatFunc K) A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP A p := (algebraMap A E).charP (algebraMap A E).injective p
  have : Algebra.IsSeparable A E :=
    ⟨fun x => (Algebra.IsSeparable.isSeparable (RatFunc K) x).tower_top A⟩
  have : IsPurelyInseparable A E := (isPurelyInseparable_iff_pow_mem A p).mpr fun x =>
    ⟨1,⟨x^p,hpow x⟩,by rw [pow_one]; rfl⟩
  intro y
  obtain ⟨v,rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable A E y
  exact v.property

end CatLib.Frobenius.External.Companion.Evaluation
