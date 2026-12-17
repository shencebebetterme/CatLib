/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:39:47 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Edge
public import CatLib.Modular.WZW.TypeE7Parents
public import CatLib.Modular.WZW.TypeE7Early

/-! # Induction on the E₇ level and secondary grading -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

/-- All rows on strictly lower levels have been solved. -/
def Layer (d : ℕ) : Prop :=
  ∀ c : L, E₇.level c.val < d → Accurate c ∧ Solved hk c

/-- At a fixed level the smaller rows also supply wall dimensions. -/
structure Before (a : L) : Prop where
  lower : Layer hk (E₇.level a.val)
  prior (c : L) : E₇.level c.val = E₇.level a.val → size c < size a → Accurate c ∧ Solved hk c

theorem accurate_zero (a : L) (h : E₇.level a.val = 0) : Accurate a := by
  have eq : a = Weight.vacuum _ _ := Subtype.ext (funext fun j =>
    Nat.eq_zero_of_le_zero ((E₇.coord_le_level a.val j).trans h.le))
  subst a
  unfold Accurate
  rw [probeValue_dimension (E₇.longestAction k)]
  exact (E₇.longestAction k).minuscule_dimension _ (by intro i; simp)

theorem Before.earlier {a : L} (b : Before hk a) (c : L)
    (hl : E₇.level c.val ≤ E₇.level a.val) (hs : size c < size a) :
    Accurate c ∧ Solved hk c := by
  rcases hl.eq_or_lt with e|h
  · exact b.prior c e hs
  exact b.lower c h

theorem Before.accurate {a : L} (b : Before hk a) : Accurate a := by
  rcases (Nat.zero_le (E₇.level a.val)).eq_or_lt with h|h
  · exact accurate_zero a h.symm
  obtain ⟨c,hc,hs⟩ := label_step a h
  have hl := level_step c a _ hc
  obtain ⟨d,s⟩ := b.earlier hk c (by omega) hs
  exact accurate_step hk c a d s (true,preferred a) hc

theorem Layer.accurate {d : ℕ} (l : Layer hk d) (a : L) (ha : E₇.level a.val ≤ d)
    (hp : (preferred a).val < 12) : Accurate a := by
  rcases (Nat.zero_le (E₇.level a.val)).eq_or_lt with h|h
  · exact accurate_zero a h.symm
  obtain ⟨c,hc,_⟩ := label_step a h
  have hl := level_eq_add c a _ hc
  rw [ite_eq_left hp] at hl
  obtain ⟨dc,sc⟩ := l c (by omega)
  exact accurate_step hk c a dc sc (true,preferred a) hc

theorem preferred_lt (a : L) (h : a.val 0 ≠ 0 ∨ a.val 2 ≠ 0 ∨ a.val 3 ≠ 0 ∨
    a.val 4 ≠ 0 ∨ a.val 5 ≠ 0 ∨ a.val 6 ≠ 0) : (preferred a).val < 12 := by
  unfold preferred
  split_ifs <;> first | decide | omega

theorem Layer.odd {d : ℕ} (l : Layer hk d) (a : L) (ha : E₇.level a.val = d)
    (hd : d % 2 = 1) : Accurate a := by
  apply l.accurate hk a ha.le
  rw [level_eq] at ha
  apply preferred_lt
  omega

theorem early_known (a : L) (x : W) (ha : Accurate a) (h : Solved hk a)
    (j : Fin 28) (he : x.degree = a.degree + eps j)
    (hj : j ∈ newIndices a) (le : j.val ≤ 6) : Known hk x := by
  refine known_step hk a x ha h j he ?_
  intro m f e
  apply early_occurs hk a x j he _ f e
  rw [mem_newIndices] at hj
  rcases hj with h|h|h|h|h|h|h|h|h
  · exact Or.inl (by tauto)
  · exact Or.inr (Or.inl (by tauto))
  · exact Or.inr (Or.inr (Or.inl (by tauto)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by tauto))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by tauto)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by tauto))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by tauto)))))))
  all_goals omega

private theorem pure_step : ∀ i : Fin 28, (∀ j : Fin 7, j ≠ 1 → eps i j ≤ 0) → i = 12 := by
  decide +kernel

theorem horizontal_preferred (a : L) (x : W) (i : Fin 28)
    (he : x.degree = a.degree + eps i) (hne : i ∉ newIndices a) :
    (preferred x).val < 12 := by
  by_contra h
  have hz : x.val 0 = 0 ∧ x.val 2 = 0 ∧ x.val 3 = 0 ∧ x.val 4 = 0 ∧
      x.val 5 = 0 ∧ x.val 6 = 0 ∧ preferred x = 12 := by
    unfold preferred at h ⊢
    split_ifs at h ⊢ <;> first | exact (h (by decide)).elim | omega
  have hi : i = 12 := by
    apply pure_step
    intro j hj
    have e : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun he j
    have h0 : x.val j = 0 := by fin_cases j <;> simp at hj ⊢ <;> omega
    omega
  rw [← hz.2.2.2.2.2.2] at hi
  subst i
  exact hne (preferred_mem a x he)

theorem Before.known {a : L} (b : Before hk a) (x : W) (i : Fin 28)
    (he : x.degree = a.degree + eps i) (hne : i ∉ newIndices a) : Known hk x := by
  rcases level_step a x i he with hor|up
  · let c : L := ⟨x.val,hor.le.trans a.property⟩
    exact known_interior hk c (b.lower.accurate hk c hor.le (horizontal_preferred a x i he hne))
  obtain ⟨c,j,hl,lt,hc,hj,le⟩ := earlier_parent a x i he up hne
  obtain ⟨dc,sc⟩ := b.prior c hl lt
  exact early_known hk c x dc sc j hc hj le

theorem Before.positive {a : L} (b : Before hk a) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
    ∃ i, x.degree = a.degree + eps i := by
  obtain ⟨⟨s,i⟩,he⟩ := vector_difference_support hk a f e x hx
  cases s
  · obtain ⟨c,rfl,hl,hs,_⟩ := negative_interior a x i he
    exact (hx (reverse_zero hk a f e c (b.earlier hk c hl hs).2 (false,i) he)).elim
  exact ⟨i,he⟩

end CatLib.WZW.TypeE7
