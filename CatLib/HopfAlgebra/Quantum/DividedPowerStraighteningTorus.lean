/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:50:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningIntegral

/-! # Toral translations through divided powers

The weight displacement translates all shifted toral binomials, at every
order. This allows arbitrary toral elements to move across a root generator
in either direction after specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "G" => generic D
local notation "S" => Specialized D

private theorem cartanFactor_mul_root (s : Half) (j i : ι) (c : ℤ) :
    cartanFactor G i c * root D s j =
      root D s j * cartanFactor G i (c + displacement D s j 1 i) := by
  have hp := Kinv_mul_E G i j
  have hn := K_mul_F G i j
  rw [Datum.w_inv, weight_inv] at hp hn
  cases s <;>
    simp only [cartanFactor, displacement, root, smul_mul_assoc, sub_mul, K_mul_E, hp, hn,
      Kinv_mul_F, Datum.w, mul_smul_comm, mul_sub, smul_smul, ← weight_add,
      Nat.cast_one, one_mul, neg_add, neg_neg] <;> rfl

private theorem genericBinomial_mul_root (s : Half) (j i : ι) (c : ℤ) (t : ℕ) :
    genericBinomial D i c t * root D s j =
      root D s j * genericBinomial D i (c + displacement D s j 1 i) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [genericBinomial, genericBinomial, smul_mul_assoc, mul_smul_comm,
      mul_assoc, ih, ← mul_assoc, cartanFactor_mul_root, mul_assoc,
      sub_add_eq_add_sub]

theorem toralBinomial_mul_dp (s : Half) (j : ι) (n : ℕ) (i : ι) (c : ℤ) (t : ℕ) :
    toralBinomial D i c t * dp D s j n =
      dp D s j n * toralBinomial D i (c + displacement D s j n i) t := by
  rw [toralBinomial, toralBinomial, dp, ← map_mul, ← map_mul]
  apply congrArg (specialize D)
  apply Subtype.ext
  change genericBinomial D i c t * divided D s j n =
    divided D s j n * genericBinomial D i (c + displacement D s j n i) t
  rw [divided, mul_smul_comm, smul_mul_assoc]
  congr 1
  induction n with
  | zero => simp [displacement]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, genericBinomial_mul_root, mul_assoc, add_assoc,
      show displacement D s j n i + displacement D s j 1 i = displacement D s j (n+1) i by
        simp [displacement, add_mul]]

theorem dp_mul_toralBinomial (s : Half) (j : ι) (n : ℕ) (i : ι) (c : ℤ) (t : ℕ) :
    dp D s j n * toralBinomial D i c t =
      toralBinomial D i (c - displacement D s j n i) t * dp D s j n := by
  rw [toralBinomial_mul_dp, sub_add_cancel]

theorem dp_torusInv (s : Half) (j : ι) (n : ℕ) (i : ι) :
    dp D s j n * specialize D (torusInv D i) =
      weight (D.param i) (displacement D s j n i) •
        (specialize D (torusInv D i) * dp D s j n) := by
  have h₁ : specialize D (torus D i) * specialize D (torusInv D i) = 1 :=
    (generator_relations D).inv_right i
  have h₂ : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
    (generator_relations D).inv_left i
  have e := congrArg (fun z => specialize D (torusInv D i) * z * specialize D (torusInv D i))
    (torus_dp D s j n i)
  simpa only [← mul_assoc, h₂, one_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc (specialize D (torusInv D i) * dp D s j n), h₁, mul_one] using e

/-- The Cartan part of the specialized algebra, including higher binomials. -/
def toralPart : Subalgebra k S :=
  Algebra.adjoin k {x | (∃ i, x = specialize D (torus D i)) ∨
    (∃ i, x = specialize D (torusInv D i)) ∨ (∃ i c t, x = toralBinomial D i c t)}

theorem torus_mem (i : ι) : specialize D (torus D i) ∈ toralPart D :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

theorem torusInv_mem (i : ι) : specialize D (torusInv D i) ∈ toralPart D :=
  Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))

theorem toralBinomial_mem (i : ι) (c : ℤ) (t : ℕ) :
    toralBinomial D i c t ∈ toralPart D :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨i,c,t,rfl⟩))

/-- A divided power normalizes the toral part in both directions. -/
theorem toralPart_slide (s : Half) (j : ι) (n : ℕ) {x : S} (hx : x ∈ toralPart D) :
    (∃ y ∈ toralPart D, x * dp D s j n = dp D s j n * y) ∧
    (∃ z ∈ toralPart D, dp D s j n * x = z * dp D s j n) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,c,t,rfl⟩
    · have h := torus_dp D s j n i
      exact ⟨⟨_, (toralPart D).smul_mem (torus_mem D i) _, h.trans (mul_smul_comm _ _ _).symm⟩,
        ⟨_, (toralPart D).smul_mem (torus_mem D i) _,
          (weight_swap _ h).trans (smul_mul_assoc _ _ _).symm⟩⟩
    · have h := dp_torusInv D s j n i
      exact ⟨⟨_, (toralPart D).smul_mem (torusInv_mem D i) _,
          (weight_swap _ h).trans (mul_smul_comm _ _ _).symm⟩,
        ⟨_, (toralPart D).smul_mem (torusInv_mem D i) _, h.trans (smul_mul_assoc _ _ _).symm⟩⟩
    · exact ⟨⟨_, toralBinomial_mem D i _ t, toralBinomial_mul_dp D s j n i c t⟩,
        ⟨_, toralBinomial_mem D i _ t, dp_mul_toralBinomial D s j n i c t⟩⟩
  | algebraMap c =>
    exact ⟨⟨_, (toralPart D).algebraMap_mem c, Algebra.commutes _ _⟩,
      ⟨_, (toralPart D).algebraMap_mem c, (Algebra.commutes _ _).symm⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨l,hl,el⟩, ⟨r,hr,er⟩⟩ := hx
    obtain ⟨⟨l',hl',el'⟩, ⟨r',hr',er'⟩⟩ := hy
    exact ⟨⟨_, (toralPart D).add_mem hl hl', by rw [add_mul, el, el', mul_add]⟩,
      ⟨_, (toralPart D).add_mem hr hr', by rw [mul_add, er, er', add_mul]⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨l,hl,el⟩, ⟨r,hr,er⟩⟩ := hx
    obtain ⟨⟨l',hl',el'⟩, ⟨r',hr',er'⟩⟩ := hy
    exact ⟨⟨_, (toralPart D).mul_mem hl hl', by rw [mul_assoc, el', ← mul_assoc, el, mul_assoc]⟩,
      ⟨_, (toralPart D).mul_mem hr hr', by rw [← mul_assoc, er, mul_assoc, er', mul_assoc]⟩⟩

end CatLib.QuantumGroup.Lusztig
