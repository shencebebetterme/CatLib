/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:32:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Detecting a simple dimension from the Gram matrix of a family

A virtual object with positive dimension and squared norm one is a
single simple object. This is useful when free objects are easy to
compare but splitting all their idempotents would be costly.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory Finset MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem simple_of_gram (k : Type*) [Field k] [IsAlgClosed k] {C : Type*}
    [Category* C] [FusionCategory k C] {J : Type*} [Fintype J]
    (X : J → C) (a : J → ℤ)
    (gram : (∑ j, ∑ l, a j * a l * (Module.finrank k (X j ⟶ X l) : ℤ)) = 1)
    {d : ℝ} (dim : ∑ j, (a j : ℝ) * fusionFPDim k (X j) = d) (pos : 0 < d) :
    ∃ i : SimpleClass C, fusionFPDim k i.rep = d := by
  let := SimpleClass.fintype k C
  let m (j : J) (i : SimpleClass C) : ℤ := Module.finrank k (i.rep ⟶ X j)
  let n (i : SimpleClass C) := ∑ j, a j * m j i
  have dot (j l : J) : (Module.finrank k (X j ⟶ X l) : ℤ) = ∑ i, m j i * m l i := by
    have e := hom_finrank_map_eq_sum_simples k (𝟭 C) (X j) (X l)
    simp only [Functor.id_obj] at e
    rw [e,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by
      rw [Nat.cast_mul,← simple_hom_finrank_swap k i.rep,mul_comm]
  have norm : ∑ i, n i ^ 2 = 1 := by
    rw [← gram]
    simp_rw [dot,mul_sum]
    rw [show (∑ j, ∑ l, ∑ i, a j * a l * (m j i * m l i)) =
      ∑ i, ∑ j, ∑ l, a j * a l * (m j i * m l i) from by
      simp_rw [show ∀ j, (∑ l, ∑ i, a j * a l * (m j i * m l i)) =
        ∑ i, ∑ l, a j * a l * (m j i * m l i) from fun _ => sum_comm]
      rw [sum_comm]]
    apply sum_congr rfl
    intro i _
    simp only [sq,n,sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have weight : ∑ i, (n i : ℝ) * fusionFPDim k i.rep = d := by
    rw [← dim]
    simp only [n,Int.cast_sum,Int.cast_mul,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [fusionFPDim_sum_simples k (X j),mul_sum]
    simp [m,mul_assoc]
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (norm ▸ (one_ne_zero : (1:ℤ) ≠ 0) :
    ∑ i, n i ^ 2 ≠ 0)
  have bound : n i ^ 2 ≤ 1 := norm ▸ single_le_sum (f:=fun j => n j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  have eq : n i ^ 2 = 1 := by have := sq_nonneg (n i); omega
  have zero (j : SimpleClass C) (_ : j ∈ univ) (h : j ≠ i) : n j = 0 := by
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun t => n t ^ 2)
      (subset_univ ({j,i} : Finset _)) (fun t _ _ => sq_nonneg _)
    rw [sum_pair h,norm,eq] at le
    nlinarith
  rw [sum_eq_single i (fun j hj h => by rw [zero j hj h];simp) (by simp)] at weight
  refine ⟨i,?_⟩
  rcases sq_eq_one_iff.mp eq with e|e
  · simpa [e] using weight
  · simp [e] at weight
    linarith [fusionFPDim_rep_pos k i]

/-- Use an arbitrary integral coefficient for the tensor unit. -/
theorem simple_of_gram_with_unit (k : Type*) [Field k] [IsAlgClosed k] {C : Type*}
    [Category* C] [FusionCategory k C] {J : Type*} [Fintype J]
    (X : J → C) (a : J → ℤ) (b : ℤ)
    (gram : b^2 + (∑ j, ∑ l, a j * a l * (Module.finrank k (X j ⟶ X l) : ℤ)) +
      2*b * ∑ j, a j * (Module.finrank k (X j ⟶ 𝟙_ C) : ℤ) = 1)
    {d : ℝ} (dim : (b : ℝ) + ∑ j, (a j : ℝ) * fusionFPDim k (X j) = d) (pos : 0 < d) :
    ∃ i : SimpleClass C, fusionFPDim k i.rep = d := by
  let Y : Option J → C := Option.rec (𝟙_ C) X
  let c : Option J → ℤ := Option.rec b a
  apply simple_of_gram k Y c _ _ pos
  · let := FusionCategory.simpleUnit (C:=C) k
    have e : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := by
      rw [finrank_hom_simple_simple k,ite_eq_left ⟨Iso.refl _⟩]
    simp only [Fintype.sum_option,Y,c,mul_one,e,Nat.cast_one,sum_add_distrib]
    simp_rw [simple_hom_finrank_swap k (𝟙_ C)]
    simp_rw [show ∀ i, a i * b = b * a i by intro i; rw [mul_comm],
      mul_assoc b, ← mul_sum]
    linarith
  · simpa [Fintype.sum_option,Y,c,fusionFPDim_unit] using dim

end CatLib.FusionCategory
