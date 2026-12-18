/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:25:30 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.Prime
public import CatLib.Classification.RankFour.NormTwentyFive
public import CatLib.Modular.TableNorm
public import CatLib.Modular.PrimeDimension.Five

/-! # The based rings of braided categories of prime global norm -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open RankFour
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2

theorem five_product (mod : r.IsModular ℂ) (dim : D = 5)
    (rank : Fintype.card (SimpleClass C) = 4)
    (two : (Finset.univ.filter fun i : L => ‖d i‖^2 = 1).card = 2) :
    Model.fibonacciSquared.Represents C := by
  obtain ⟨A,_,aw,_⟩ := prime_data r mod (by decide : Nat.Prime 5) (by simpa using dim)
  have ones : A.ones.card = 2 := by simpa only [PrimeData.ones,aw] using two
  have other : A.other.card = 2 := by have := A.split;omega
  obtain ⟨e,_,form⟩ := category_census ℂ rank
  apply (Model.fibonacciSquared.represents_iff e).mpr
  apply norm_twenty_five form
  apply Nat.cast_injective (R := ℂ)
  rw [table_norm r mod e]
  have h := congrArg Complex.ofReal (A.sum_codegrees ones other)
  simp only [Complex.ofReal_sum,Complex.ofReal_div,aw,ribbonDimension_norm_sq] at h
  simp only [dim]
  norm_num at h ⊢
  exact h

theorem prime_global_dimension {p : ℕ} (hp : p.Prime) (dim : D = p) :
    IsPointedTensorCategory (C := C) ∨
    (p = 5 ∧ r.IsModular ℂ ∧ Model.fibonacciSquared.Represents C) := by
  rcases prime_braided hp r dim with pt|⟨e,rank,mod,two⟩
  · exact .inl pt
  exact .inr ⟨e,mod,five_product r mod (by simpa [e] using dim) rank two⟩

/-- Prime global norm, with the two exceptional fusion rules recorded at
the level of based Grothendieck rings. -/
theorem prime_global_norm (h : (absNorm D).Prime) :
    IsPointedTensorCategory (C := C) ∨
    (D = 5 ∧ r.IsModular ℂ ∧ Model.fibonacciSquared.Represents C) ∨
    ((D = (5 + (Real.sqrt 5:ℂ))/2 ∨ D = (5 - (Real.sqrt 5:ℂ))/2) ∧
      ∃ P : RankTwo.Presentation ℂ C, P.n = 1) := by
  have w : Witness C D := of_spherical _ r.isSpherical
  rcases squarefree_codegrees w h.prime.squarefree with ⟨z,hz⟩|fib
  · have nonneg : 0 ≤ z := by
      have a : (∑ i : L, ‖d i‖^2) = (z:ℝ) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum,Complex.ofReal_intCast,← hz]
        exact Finset.sum_congr rfl fun i _ => ribbonDimension_norm_sq r i
      have b : 0 ≤ (z:ℝ) := by rw [← a];exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact_mod_cast b
    have dim : D = (z.toNat:ℂ) := by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg nonneg]
    rw [dim,absNorm_nat] at h
    rcases prime_global_dimension r h dim with pt|⟨e,mod,f⟩
    · exact .inl pt
    exact .inr (.inl ⟨by simpa [e] using dim,mod,f⟩)
  · exact .inr (.inr fib)

end CatLib.Codegree
