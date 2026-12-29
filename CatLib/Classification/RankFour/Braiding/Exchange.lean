/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:04:43 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.Center

/-!
# Two equally sized labels exchanged by an invertible object

The even parts S′, 2D2 and adjoint SU(2) at level six have the same
orbit structure. The fourth column of the square of the exchanged
simple may be treated uniformly whether or not it is self-dual.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory QuarticPrimitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

/-- Multiplication by label 1 exchanges the two noninvertibles, and
each occurs with multiplicity `p` in the square of label 2. -/
structure Exchange (m : Model) (p : ℕ) : Prop where
  outside : ∀ i, LowRankModular.four i ≠ m
  pos : 0 < p
  involution : m.table 1 1 = ![1,0,0,0]
  exchange : m.table 1 2 = ![0,0,0,1]
  square : m.table 2 2 = ![1,0,p,p] ∨ m.table 2 2 = ![0,1,p,p]

namespace Exchange

theorem sPrime : Exchange .evenPartSPrime 1 :=
  ⟨by decide,by decide,rfl,rfl,.inr rfl⟩

theorem twoDTwo : Exchange .evenPart2D2 2 :=
  ⟨by decide,by decide,rfl,rfl,.inl rfl⟩

theorem levelSix : Exchange .adjointSU2Level6 1 :=
  ⟨by decide,by decide,rfl,rfl,.inl rfl⟩

variable {m : Model} {p : ℕ} (E : Exchange m p)
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = m.table)
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
include E h

lemma dims :
    dim e 0 = 1 ∧ dim e 1 = 1 ∧ dim e 3 = dim e 2 ∧
    dim e 2 ^ 2 = 1 + 2 * (p:ℝ) * dim e 2 := by
  let := Fintype.ofEquiv _ e
  have d := dim_character e
  have u := dim_unit e (m.table_laws.simple_labels ℂ e h).1
  have xx := d.map_mul 1 1
  have xy := d.map_mul 1 2
  have yy := d.map_mul 2 2
  simp [h,E.involution,E.exchange,Fin.sum_univ_four,u,Matrix.cons_val] at xx xy
  have one : dim e 1 = 1 := by nlinarith only [xx,d.positive 1]
  rw [one,one_mul] at xy
  refine ⟨u,one,xy.symm,?_⟩
  rcases E.square with sq|sq <;>
    simp [h,sq,Fin.sum_univ_four,u,one,← xy,Matrix.cons_val] at yy <;>
    nlinarith only [yy]

lemma dim_bounds : 2 * (p:ℝ) < dim e 2 ∧ dim e 2 < 2 * (p:ℝ) + 1 := by
  let := Fintype.ofEquiv _ e
  have hpos : 0 < (p:ℝ) := by exact_mod_cast E.pos
  have q := (E.dims e h).2.2.2
  have pos := (dim_character e).positive 2
  have low : 2 * (p:ℝ) < dim e 2 := by
    apply (mul_lt_mul_iff_left₀ pos).mp
    linarith only [q]
  refine ⟨low,?_⟩
  by_contra! ge
  have one : 1 < dim e 2 := by linarith
  nlinarith only [q,one,mul_le_mul_of_nonneg_right ge pos.le]

lemma nonintegral : ¬∃ n : ℤ, dim e 2 = n := by
  rintro ⟨n,eq⟩
  obtain ⟨lo,hi⟩ := E.dim_bounds e h
  rw [eq] at lo hi
  have small : (2:ℤ) * p < n := by exact_mod_cast lo
  have large : n < (2:ℤ) * p + 1 := by exact_mod_cast hi
  omega

lemma center : (Z).mem (e 1) ∧ ¬ (Z).mem (e 2) := by
  have ne := E.nonintegral e h
  have notY : ¬ (Z).mem (e 2) := fun hy => ne (transparent_integral _ hy)
  refine ⟨?_,notY⟩
  obtain ⟨i,hi,hz⟩ := m.nonunit_transparent e h E.outside
  fin_cases i
  · exact (hi rfl).elim
  · exact hz
  · exact (notY hz).elim
  · obtain ⟨n,eq⟩ := transparent_integral (e 3) hz
    exact (ne ⟨n,(E.dims e h).2.2.1.symm.trans eq⟩).elim

end Exchange
end CatLib.RankFour.Model
