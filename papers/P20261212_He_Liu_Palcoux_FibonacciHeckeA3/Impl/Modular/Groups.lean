/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Coordinates
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Traces

/-! # Converting trace identities to real quadratic moments

The common first column and the quadratic Galois column determine
the reference vector. The contribution on the twist-one group depends
only on the remaining entry at label nine.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
namespace Modular.Moments

def v : Vec := fun i => vac i

theorem dims : ∀ k, part band (v*v) k = ![10,4,36,8,32,0] k := by
  have e : ∀ k, (∑ i ∈ Finset.univ.filter (fun i => band i = k), vac i * vac i) =
      (![10,4,36,8,32,0] k : ℤ) := by decide +kernel
  intro k
  have h := congrArg (Int.cast (R := ℝ)) (e k)
  simp only [Int.cast_sum,Int.cast_mul] at h
  refine h.trans ?_
  fin_cases k <;> norm_num

theorem root_part (f : Vec) :
    part band f 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 9 + f 10 := by
  rw [part,show (Finset.univ.filter (fun i => band i = 0)) = {0,1,2,3,4,9,10} by decide +kernel]
  simp
  ring

theorem grouped (f : Vec) (w : Fin 6 → ℂ) :
    ∑ i, w (band i) * f i = ∑ k, w k * part band f k := by
  rw [← Finset.sum_fiberwise Finset.univ band]
  apply Finset.sum_congr rfl
  intro k _
  rw [part,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem test (a : Datum) (f : Vec) (u z q : ℝ)
    (cf : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, σ (f i : ℂ) = f i)
    (cu : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (u : ℂ) = u)
    (root : part band f 0 = q)
    (total : ∑ i, (f i : ℂ) = (z : ℂ))
    (twist : ∑ i, (a.t i)⁻¹ * (f i : ℂ) = u * (2 * (φ : ℂ) - 1)) :
    Test band f z q (8*u) := by
  obtain ⟨p,s⟩ := a.traces (fun i => (f i : ℂ)) cf u cu twist
  have total' : ∑ i, (1 : ℂ) * (f i : ℂ) = z := by simpa only [one_mul] using total
  rw [grouped f (fun _ => 1)] at total'
  rw [grouped f] at p s
  have six (g : Fin 6 → ℂ) :
      ∑ k, g k = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + g 5)))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [six] at total' p s
  norm_num at total' p s
  refine ⟨root,?_,?_,?_⟩ <;> apply Complex.ofReal_injective <;>
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_zero]
  · linear_combination total'
  · linear_combination p
  · linear_combination s

theorem identify (d : Vec) (h0 : d 0 = -1) (h1 : d 1 = 1) (h2 : d 2 = 0)
    (h3 : d 3 = 0) (h4 : d 4 = 0) (h10 : d 10 = -d 9)
    (hs : d 9 = -2 ∧ ∀ i, band i ≠ 0 → d i = if band i = 2 then v i else -v i) :
    ∀ i, d i = (goal i : ℝ) := by
  intro i
  by_cases u : band i = 0
  · have p : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 9 ∨ i = 10 :=
      (show ∀ j, band j = 0 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 9 ∨ j = 10
        by decide +kernel) i u
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [h0,h1,h2,h3,h4,hs.1,h10,goal]
  have g := (show ∀ i, band i ≠ 0 → goal i = if band i = 2 then vac i else -vac i
    by decide +kernel) i u
  rw [hs.2 i u,g]
  simp only [v,apply_ite (Int.cast (R := ℝ)),Int.cast_neg]

end Modular.Moments
end CatLib.MoritaClassification
