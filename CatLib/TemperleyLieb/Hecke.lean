/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:42:10 +08:00
-/
module

public import CatLib.TemperleyLieb.Generators
public import CatLib.BraidGroup.Hecke.Representation

/-! # The Temperley–Lieb quotient of the Hecke tower

Over any commutative ring, with a loop parameter `δ` and a root `z` of
`X² + δ X + 1`, a crossing acts by `z + Uᵢ`. No choice of square root
and no additional invertibility hypotheses are needed.
-/

@[expose] public section
noncomputable section

namespace CatLib.TemperleyLieb.TL

open HeckeAlgebra

variable {k : Type*} [CommRing k] {δ : k} {n : ℕ}

/-- Distant cup-cap generators commute, by placing the left one below the last
two free strands and then applying the tower inclusion as needed. -/
theorem gen_comm (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (h : i + 2 ≤ j) :
    gen k δ i hi * gen k δ j hj = gen k δ j hj * gen k δ i hi := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = j + 1
    · subst n
      simpa only [addStrand_gen] using
        (gen_mul_addStrand_addStrand (gen k δ i (show i + 1 < j by omega))).symm
    · have u := ih (by omega) (by omega)
      simpa only [addStrand_mul, addStrand_gen] using congrArg (addStrand k δ n) u

/-- The generating diagrams linearly span all products with the unit. -/
theorem induction_gen {P : TL k δ n → Prop} (x : TL k δ n) (one : P 1)
    (step : ∀ i hi y, P y → P (gen k δ i hi * y))
    (add : ∀ y z, P y → P z → P (y + z)) (smul : ∀ (r : k) y, P y → P (r • y)) :
    P x := by
  refine induction_on x (by simpa using smul 0 1 one) ?_ add smul
  intro D
  induction D using Diagram.induction_cupCap with
  | hid => rwa [basis_id]
  | hstep d i hi ih hl =>
    simpa only [gen_eq, basis_mul_basis, hl, pow_zero, one_smul] using step i hi _ ih

variable {z : k} (h : z * z + δ * z + 1 = 0)

private theorem shifted_sandwich {A : Type*} [Ring A] [Algebra k A] (x y : A)
    (hx : x * x = δ • x) (hxy : x * y * x = x) (hz : z * z + δ * z + 1 = 0) :
    (z • (1 : A) + x) * (z • (1 : A) + y) * (z • (1 : A) + x) =
      z • z • z • (1 : A) + z • z • (x + y) + z • (x * y + y * x) := by
  have he : z • z • x + z • δ • x + x = 0 := by
    simpa only [add_smul, mul_smul, one_smul, zero_smul, mul_comm δ z] using
      congrArg (· • x) hz
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    smul_add, hx, hxy]
  conv_rhs => rw [← add_zero (_ + _ + _), ← he]
  abel

/-- The algebra quotient determined by the cup-cap generators. -/
def heckeQuotient (n : ℕ) (h : z * z + δ * z + 1 = 0) :
    HeckeAlgebra k (z + z + δ) 1 n →ₐ[k] TL k δ n :=
  lift _ _ (fun i => z • 1 + gen k δ i.val (by omega))
    (fun i => by
      have he : z • z • (1 : TL k δ n) + δ • z • (1 : TL k δ n) + 1 = 0 := by
        simpa only [add_smul, mul_smul, one_smul, zero_smul] using
          congrArg (· • (1 : TL k δ n)) h
      simp only [add_mul, mul_add, add_smul, smul_add, mul_smul_comm, smul_mul_assoc, one_mul,
        mul_one, gen_mul_self, map_one]
      conv_lhs => rw [← add_zero (_ + _ + _), ← he]
      abel)
    (fun i j hij => by
      rw [shifted_sandwich _ _ (gen_mul_self _ _) (gen_mul_gen_mul_gen _ _ _ _ (.inl hij)) h,
        shifted_sandwich _ _ (gen_mul_self _ _) (gen_mul_gen_mul_gen _ _ _ _ (.inr hij)) h,
        add_comm (gen _ _ _ _), add_comm (gen _ _ _ _ * _)])
    (fun i j hij => by
      simp only [add_mul, mul_add, smul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
        gen_comm (n := n) (δ := δ) i.val j.val (by omega) (by omega) hij]
      abel)

@[simp] theorem heckeQuotient_T (i : Fin (n - 1)) :
    heckeQuotient n h (T (z + z + δ) 1 i) = z • 1 + gen k δ i.val (by omega) :=
  lift_T _ _ _ _ _ _ i

/-- Every diagram lifts to the Hecke algebra. -/
theorem heckeQuotient_surjective (n : ℕ) : Function.Surjective (heckeQuotient n h) := by
  intro x
  induction x using induction_gen with
  | one => exact ⟨1, map_one _⟩
  | add x y hx hy => exact (heckeQuotient n h).range.add_mem hx hy
  | smul a x hx => exact (heckeQuotient n h).range.toSubmodule.smul_mem a hx
  | step i hi x hx =>
    apply (heckeQuotient n h).range.mul_mem _ hx
    refine ⟨T _ _ ⟨i, by omega⟩ - z • 1, ?_⟩
    change heckeQuotient n h _ = _
    rw [map_sub, heckeQuotient_T, map_smul, map_one, add_sub_cancel_left]

/-- The Hecke and Temperley–Lieb inclusions commute with the quotient. -/
theorem heckeQuotient_incl (n : ℕ) :
    (heckeQuotient (n + 1) h).comp (incl (z + z + δ) 1 (Nat.le_succ n)) =
      (addStrandHom k δ n).comp (heckeQuotient n h) := by
  apply HeckeAlgebra.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_T, heckeQuotient_T, heckeQuotient_T,
    map_add, map_smul, map_one, addStrandHom_apply, addStrand_gen]
  rfl

end CatLib.TemperleyLieb.TL
