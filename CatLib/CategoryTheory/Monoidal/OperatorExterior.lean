module

public import CatLib.CategoryTheory.Monoidal.OperatorAlternation

/-!
# Detecting nonzero alternating powers by operator pairings

If the scalar pairings of two indexed families of vectors form the identity
matrix, applying the matching contraction test to the unnormalized
antisymmetrizer gives `1`. Only the diagonal insertion contributes at each
step. This argument works for any pairing `𝟙 ⟶ X ⊗ Y`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {W : ℕ → C} {V X Y : C}

local notation "T" => tensorRight X
local notation "I" => (𝟙_ C)
local notation "A" => InvolutiveCrossing.neg (tensorCrossing X)
local notation "pwr" n => InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [SymmetricCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {S : OperatorSystem k W}

namespace OperatorSystem.Character
variable (χ : S.Character) (e : 𝟙_ C ⟶ X ⊗ Y)

/-- The determinant of the identity matrix is one, in the form of a test
on the alternating word of a biorthogonal family. -/
theorem exists_alternating_test (n : ℕ)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W Y)
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre e) = if i = j then 1 else 0) :
    ∃ t : χ.Test (pwr n), t.eval ((tensorWord n x).pre ((A).sum (I) n)) = 1 := by
  induction n with
  | zero =>
    refine ⟨χ.scalarTest, ?_⟩
    rw [InvolutiveCrossing.sum, pre_id]
    exact χ.one
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun i => x i.succ) (fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) (by
        intro i j
        simpa only [Fin.succ_inj] using hxy i.succ j.succ)
    refine ⟨t.extend e (hy 0), ?_⟩
    let P := fun z : OperatorFamily W X => χ.eval ((z.product (y 0)).pre e) = 0
    have hp (i : Fin n) : P (x i.succ) := by
      unfold P
      rw [hxy, ite_eq_right (Fin.succ_ne_zero i)]
    have hz (a : OperatorFamily W (pwr n)) (z : OperatorFamily W X)
        (ha : a ∈ S.space _) (hz : z ∈ S.space _) (h : P z) :
        (t.extend e (hy 0)).eval (a.product z) = 0 := by
      rw [t.extend_product e (hy 0) ha hz, h, mul_zero]
    rw [alternating_last P n x hx hp _ hz]
    have hm := S.pre (tensorWord_mem n (fun i => x i.succ) (fun i => hx i.succ)) ((A).sum (I) n)
    exact (t.extend_product e (hy 0) hm (hx 0)).trans (by rw [ht, hxy, ite_eq_left rfl, one_mul])

/-- Nondegenerate scalar pairings of size `n` force the unnormalized
alternating operator on `X^n` to be nonzero. -/
theorem alternating_sum_ne_zero (n : ℕ)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W Y)
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre e) = if i = j then 1 else 0) :
    (A).sum (I) n ≠ 0 := by
  obtain ⟨t, ht⟩ := χ.exists_alternating_test e n x y hx hy hxy
  intro h
  rw [h, pre_zero, map_zero] at ht
  exact zero_ne_one ht

/-- Over a field where `n! ≠ 0`, a biorthogonal family detects a nonzero
summand `⋀ⁿ X`. -/
theorem antisymmetrizer_ne_zero (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W Y)
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre e) = if i = j then 1 else 0) :
    antisymmetrizer k X n ≠ 0 := by
  intro h
  have q := congrArg ((n.factorial : k) • ·) h
  rw [antisymmetrizer, InvolutiveCrossing.projector, smul_inv_smul₀ hn, smul_zero] at q
  exact χ.alternating_sum_ne_zero e n x y hx hy hxy q

end OperatorSystem.Character
end CatLib
