/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:46:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPower

/-! # The relations in Lusztig's specialization

The divided Serre identities hold for every admissible parameter,
including roots of unity at which the Serre factorial vanishes.
They imply the ordinary Serre relations, giving a canonical morphism
from the Drinfeld–Jimbo presentation to Lusztig's specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

theorem integral_serre (s : Half) {i j : ι} (h : i ≠ j) :
    ∑ r ∈ range (D.mult i j + 2), (-1 : Coeff)^r •
      (power D s i (D.mult i j + 1 - r) * power D s j 1 * power D s i r) = 0 := by
  let m := D.mult i j
  let u := (generic D).param i
  have hn : quantumFactorial u (m+1) ≠ 0 := factorial_ne_zero (D.pos i) _
  have e : dividedSerre u m (root D s i) (root D s j) = 0 := by
    cases s
    · exact dividedSerre_E (generic D) h hn
    · exact dividedSerre_F (generic D) h hn
  apply (show Function.Injective (integral D).val from Subtype.val_injective)
  rw [map_sum, map_zero, ← e, dividedSerre]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul, map_mul, map_mul]
  change (-1 : Coeff)^r • (divided D s i (m+1-r) * divided D s j 1 * divided D s i r) = _
  rw [divided_one, divided, divided, ← IsScalarTower.algebraMap_smul Frac,
    map_pow, map_neg, map_one, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_assoc, ← mul_inv, mul_comm (quantumFactorial _ (m+1-r)),
    div_eq_mul_inv]

/-- The Serre relation in divided generators, with no factorial hypothesis. -/
theorem dp_serre (s : Half) {i j : ι} (h : i ≠ j) :
    ∑ r ∈ range (D.mult i j + 2), (-1 : k)^r •
      (dp D s i (D.mult i j + 1 - r) * dp D s j 1 * dp D s i r) = 0 := by
  have e := congrArg (specialize D) (integral_serre D s h)
  simpa only [map_sum, specialize_smul, map_mul, map_pow, map_neg, map_one, map_zero, dp] using e

/-- Recovery of the ordinary Serre polynomial without dividing at `q`. -/
theorem ordinary_serre (s : Half) {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (dp D s i 1) (dp D s j 1) = 0 := by
  let m := D.mult i j
  let u := D.param i
  rw [serre_expansion]
  refine Eq.trans ?_ (show quantumFactorial u (m+1) • _ = (0 : Specialized D) from
    (congrArg (quantumFactorial u (m+1) • ·) (dp_serre D s h)).trans (smul_zero _))
  rw [Finset.smul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ m+1 := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [ordinary_pow, ordinary_pow, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, smul_smul]
  apply congrArg (· • (dp D s i (m+1-r) * dp D s j 1 * dp D s i r))
  rw [mul_assoc, mul_assoc, mul_comm (quantumFactorial _ (_-r)),
    quantumChoose_mul_factorials _ _ r hr', mul_comm]

/-- Integral lifts of all ordinary Chevalley generators. -/
def symbol : Generator ι → integral D
  | .E i => power D .pos i 1
  | .F i => power D .neg i 1
  | .K i => torus D i
  | .Kinv i => torusInv D i

@[simp] theorem symbol_val (g : Generator ι) : (symbol D g).val = gen (generic D) g := by
  cases g with
  | E i => exact divided_one D .pos i
  | F i => exact divided_one D .neg i
  | K | Kinv => rfl

def generator (g : Generator ι) : Specialized D := specialize D (symbol D g)

private theorem specialize_commutes {a b : Generator ι}
    (h : gen (generic D) a * gen (generic D) b = gen (generic D) b * gen (generic D) a) :
    generator D a * generator D b = generator D b * generator D a := by
  rw [generator, generator, ← map_mul, ← map_mul]
  apply congrArg (specialize D)
  apply Subtype.ext
  simpa only [Subalgebra.coe_mul, symbol_val] using h

private theorem specialize_weight {a b : Generator ι} (i : ι) (z : ℤ)
    (h : gen (generic D) a * gen (generic D) b =
      weight ((generic D).param i) z • (gen (generic D) b * gen (generic D) a)) :
    generator D a * generator D b =
      weight (D.param i) z • (generator D b * generator D a) := by
  have e : symbol D a * symbol D b =
      (T (D.d i * z) : Coeff) • (symbol D b * symbol D a) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, symbol_val, Subalgebra.coe_smul]
    rw [← IsScalarTower.algebraMap_smul Frac, map_local_weight _ _ generic_weight]
    exact h
  rw [generator, generator, ← map_mul, e, specialize_smul, map_local_weight _ _ (eval_weight _),
    map_mul]
  rfl

private theorem denominator (φ : Coeff →+* k) (q : kˣ)
    (h : ∀ a, φ (T a) = weight q a) (d : ℕ) :
    φ (T d - T (-(d : ℤ))) = ((q ^ d : kˣ) : k) - ((q ^ d : kˣ) : k)⁻¹ := by
  rw [map_sub, h, h, weight_eq, weight_eq, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val]

private theorem specialize_commutator (i : ι) :
    generator D (.E i) * generator D (.F i) - generator D (.F i) * generator D (.E i) =
      D.coeff i • (generator D (.K i) - generator D (.Kinv i)) := by
  have e : (T (D.d i) - T (-(D.d i : ℤ)) : Coeff) •
      (symbol D (.E i) * symbol D (.F i) - symbol D (.F i) * symbol D (.E i)) =
      symbol D (.K i) - symbol D (.Kinv i) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, symbol_val, Subalgebra.coe_smul]
    rw [← IsScalarTower.algebraMap_smul Frac, denominator _ _ generic_weight]
    change _ • (E (generic D) i * F (generic D) i - F (generic D) i * E (generic D) i) = _
    rw [commutator, smul_smul, Datum.coeff]
    exact (congrArg (· • (K (generic D) i - Kinv (generic D) i))
      (mul_inv_cancel₀ (sub_ne_zero.mpr ((generic D).admissible i)))).trans (one_smul _ _)
  have he := congrArg (specialize D) e
  rw [specialize_smul, denominator _ _ (eval_weight _)] at he
  unfold generator
  rw [← map_mul, ← map_mul, ← map_sub (specialize D), ← map_sub (specialize D)]
  exact (inv_smul_eq_iff₀ (sub_ne_zero.mpr (D.admissible i))).mpr he.symm |>.symm

theorem generator_relations : Relations D (generator D) where
  inv_right i := by
    rw [generator, generator, ← map_mul, ← map_one (specialize D)]
    apply congrArg (specialize D)
    exact Subtype.ext (K_mul_Kinv (generic D) i)
  inv_left i := by
    rw [generator, generator, ← map_mul, ← map_one (specialize D)]
    apply congrArg (specialize D)
    exact Subtype.ext (Kinv_mul_K (generic D) i)
  torus i j := specialize_commutes D (QuantumGroup.torus (generic D) i j)
  pos i j := specialize_weight D i (D.A i j) (K_mul_E (generic D) i j)
  neg i j := by
    have h := K_mul_F (generic D) i j
    rw [Datum.w_inv, weight_inv] at h ⊢
    exact specialize_weight D i (-(D.A i j)) h
  comm := specialize_commutator D
  cross _ _ h := specialize_commutes D (E_mul_F (generic D) h)
  serreE _ _ h := ordinary_serre D .pos h
  serreF _ _ h := ordinary_serre D .neg h

/-- Canonical map from the ordinary presentation to the divided-power specialization. -/
def fromOrdinary : U D →ₐ[k] Specialized D := lift D _ (generator_relations D)

@[simp] theorem fromOrdinary_gen (g : Generator ι) :
    fromOrdinary D (gen D g) = generator D g := lift_gen _ _ _ _

end CatLib.QuantumGroup.Lusztig
