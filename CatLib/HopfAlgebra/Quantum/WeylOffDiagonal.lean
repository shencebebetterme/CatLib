/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:54:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylAdjoint
public import CatLib.HopfAlgebra.Quantum.HigherSerre

/-! # Quantum reflection of every divided-power generator

For any symmetrizable datum and any specialization, the Weyl
equivalence conjugates the generators to explicit elements of the
specialized algebra. Off the reflecting node, the formula is a finite
signed sum of the two adjacent divided powers around the given generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)

/-- Image of a divided-power generator under a single quantum reflection. -/
def reflectedDP (s : Half) (j : ι) (n : ℕ) : Specialized D :=
  if i = j then
    match s with
    | .pos => (-weight (D.param i) (1+n))^n • (dp D .neg i n * specialize D (torusInv D i)^n)
    | .neg => (-weight (D.param i) (-1+n))^n • (dp D .pos i n * specialize D (torus D i)^n)
  else
    let z := n * D.mult i j
    ∑ b ∈ range (z+1),
      (match s with
      | .pos => (-weight (D.param i) (-1))^(z-b)
      | .neg => (-weight (D.param i) 1)^b) •
        (dp D s i (z-b) * dp D s j n * dp D s i b)

/-- Image of a toral generator. -/
def reflectedTorus (j : ι) : Specialized D :=
  if i = j then specialize D (torusInv D i)
  else specialize D (torus D j) * specialize D (torus D i)^D.mult i j

/-- Image of an inverse toral generator. -/
def reflectedTorusInv (j : ι) : Specialized D :=
  if i = j then specialize D (torus D i)
  else specialize D (torusInv D j) * specialize D (torusInv D i)^D.mult i j

variable {i j : ι}

theorem reflectedDP_pos (hij : i ≠ j) (n : ℕ) :
    reflectedDP D i .pos j n =
      (-weight (D.param i) (-1))^(n * D.mult i j) •
        higherAdjoint D .pos i (n * D.mult i j) (dp D .pos j n) (n * D.mult i j) := by
  rw [reflectedDP, ite_eq_right hij, higherAdjoint, smul_sum]
  refine sum_congr rfl fun b hb => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hb)
  rw [smul_smul, sub_self, zero_add,
    ← pow_sub_mul_pow (-weight (D.param i) (-1)) h, mul_assoc _ ((-weight (D.param i) (-1))^b),
    ← mul_pow, neg_mul_neg,
    ← weight_add, neg_add_cancel, weight_zero, one_pow, mul_one]

theorem reflectedDP_neg (hij : i ≠ j) (n : ℕ) :
    reflectedDP D i .neg j n =
      higherAdjoint D .neg i (n * D.mult i j) (dp D .neg j n) (n * D.mult i j) := by
  simp [reflectedDP, hij, higherAdjoint]

theorem reflectedDP_of_zero (hij : i ≠ j) (h : D.A i j = 0) (s : Half) (n : ℕ) :
    reflectedDP D i s j n = dp D s j n := by
  cases s <;> simp [reflectedDP, hij, Datum.mult, h]

namespace WeightModule.Weyl
variable {D} {X : WeightModule D} (i : ι) (hX : X.HasIntegralWeights)

/-- The conjugation formula on the whole module, uniformly in the
reflecting node, generator, sign and divided-power order. -/
theorem conj_dp (s : Half) (j : ι) (n : ℕ) :
    (equiv X i hX).conj (X.obj.ρ (dp D s j n)) = X.obj.ρ (reflectedDP D i s j n) := by
  by_cases hij : i = j
  · subst j
    rw [reflectedDP.eq_def, ite_eq_left rfl]
    cases s
    · simpa only [map_smul] using conj_pos i hX n
    · simpa only [map_smul] using conj_neg i hX n
  apply conj_eq
  intro a x hx
  cases s with
  | pos =>
    rw [reflectedDP_pos D hij, map_smul X.obj.ρ, LinearMap.smul_apply]
    refine adjoint_pos i _ _ (fun t => (dp_cross D (Ne.symm hij) n t).symm)
      (higherSerre D .pos hij n) hx (hx.shift .pos j n) ?_
    simp only [Pi.add_apply, displacement, ← D.neg_mult hij, Nat.cast_mul]
    ring
  | neg =>
    rw [reflectedDP_neg D hij]
    refine adjoint_neg i _ _ (fun t => dp_cross D hij t n)
      (higherSerre D .neg hij n) hx (hx.shift .neg j n) ?_
    simp only [Pi.add_apply, displacement, ← D.neg_mult hij, Nat.cast_mul, neg_neg]

theorem conj_torus_all (j : ι) :
    (equiv X i hX).conj (X.obj.ρ (specialize D (torus D j))) =
      X.obj.ρ (reflectedTorus D i j) := by
  rw [reflectedTorus]
  split
  · subst j; exact conj_torus i hX
  · exact conj_torus_of_ne i hX j ‹i ≠ j›

theorem conj_torusInv_all (j : ι) :
    (equiv X i hX).conj (X.obj.ρ (specialize D (torusInv D j))) =
      X.obj.ρ (reflectedTorusInv D i j) := by
  rw [reflectedTorusInv]
  split
  · subst j; exact conj_torusInv i hX
  · exact conj_torusInv_of_ne i hX j ‹i ≠ j›

include hX in
/-- Pointwise action of the reflected generator on arbitrary vectors. -/
theorem dp_apply (s : Half) (j : ι) (n : ℕ) (x : X.obj.V) :
    operator X i (X.obj.ρ (dp D s j n) x) = X.obj.ρ (reflectedDP D i s j n) (operator X i x) := by
  have e := LinearMap.congr_fun (conj_dp i hX s j n) (equiv X i hX x)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at e
  exact e

theorem conj_mul (f g : Module.End k X.obj.V) :
    (equiv X i hX).conj (f * g) = (equiv X i hX).conj f * (equiv X i hX).conj g :=
  (equiv X i hX).conj_comp g f

/-- Every reflected action is represented by a single specialized
element, simultaneously on all integral modules. No faithfulness of
the collection of representations is required. -/
theorem conj_uniform (f : Specialized D) :
    ∃ g : Specialized D, ∀ (X : WeightModule D) (hX : X.HasIntegralWeights),
      (equiv X i hX).conj (X.obj.ρ f) = X.obj.ρ g := by
  induction f using generator_induction D with
  | one =>
    refine ⟨1, fun X hX => ?_⟩
    ext
    simp
  | smul r y hy =>
    obtain ⟨g,hg⟩ := hy
    exact ⟨r • g, fun X hX => by rw [map_smul, map_smul, hg, map_smul]⟩
  | add y z hy hz =>
    obtain ⟨g,hg⟩ := hy
    obtain ⟨g',hg'⟩ := hz
    exact ⟨g+g', fun X hX => by rw [map_add, map_add, hg, hg', map_add]⟩
  | gen s j n y hy =>
    obtain ⟨g,hg⟩ := hy
    exact ⟨reflectedDP D i s j n * g, fun X hX =>
      by rw [map_mul, conj_mul, conj_dp, hg, map_mul]⟩
  | tor j y hy =>
    obtain ⟨g,hg⟩ := hy
    exact ⟨reflectedTorus D i j * g, fun X hX =>
      by rw [map_mul, conj_mul, conj_torus_all, hg, map_mul]⟩
  | inv j y hy =>
    obtain ⟨g,hg⟩ := hy
    exact ⟨reflectedTorusInv D i j * g, fun X hX =>
      by rw [map_mul, conj_mul, conj_torusInv_all, hg, map_mul]⟩

end WeightModule.Weyl
end CatLib.QuantumGroup.Lusztig
