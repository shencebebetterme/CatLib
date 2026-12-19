/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:51:37 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.GeneratorRecognition
public import CatLib.Models.SlTwo.EvenFusion

/-! # Tensor powers at the far end of the odd-level even alcove -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 990000
variable {r : ℕ}
local notation "J" => Fin (r+1)
set_option backward.isDefEq.respectTransparency false

/-- Neighbours in the fusion graph of the largest even weight. -/
def step (i j : J) : ℕ :=
  if i.val + j.val = r ∨ i.val + j.val = r+1 then 1 else 0

theorem even_top {k : ℕ} (odd : k % 2 = 1) (i j : Fin (k/2+1)) :
    evenTable k i (Fin.last _) j = step i j := by
  change fusionCoeff k (2*i.val) (2*(k/2)) (2*j.val) = _
  unfold fusionCoeff step
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- Unfold the loop into a path. Parity selects one lift of each vertex. -/
def height (n : ℕ) (j : J) : ℕ :=
  if n % 2 = 0 then 2*j.val else 2*r+1 - 2*j.val

theorem predecessor {n : ℕ} {j : J} (h : height (n+1) j ≤ n+1) :
    ∃ i : J, height n i ≤ n ∧ step i j = 1 := by
  by_cases b : n % 2 = 0 ∨ j.val = 0
  · refine ⟨⟨r-j.val,by omega⟩,?_⟩
    simp only [step,height] at *
    split_ifs at * <;> omega
  · refine ⟨⟨r+1-j.val,by omega⟩,?_⟩
    simp only [step,height] at *
    split_ifs at * <;> omega

theorem bounds {n : ℕ} {i j : J} (h : height n i ≤ n) (s : step i j ≠ 0) :
    height (n+1) j ≤ n+1 ∧ (height (n+1) j = n+1 → height n i = n) := by
  unfold height step at *
  split_ifs at * <;> omega

theorem walk (a : ℕ → J → ℕ) (base : ∀ i, a 0 i = if i = 0 then 1 else 0)
    (mul : ∀ n j, a (n+1) j = ∑ i, a n i * step i j) (n : ℕ) (j : J) :
    (0 < a n j ↔ height n j ≤ n) ∧ (height n j = n → a n j = 1) := by
  induction n generalizing j with
  | zero =>
    rw [base]
    simp only [height, Nat.zero_mod, ite_true,Fin.ext_iff,Fin.val_zero]
    split <;> omega
  | succ n ih =>
    rw [mul]
    have prop (i : J) (nz : a n i * step i j ≠ 0) :=
      bounds ((ih i).1.mp (Nat.pos_of_ne_zero (left_ne_zero_of_mul nz))) (right_ne_zero_of_mul nz)
    constructor
    · constructor
      · intro p
        obtain ⟨i,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero p.ne'
        exact (prop i nz).1
      · intro h
        obtain ⟨i,hi,hs⟩ := predecessor h
        exact lt_of_lt_of_le (show 0 < a n i * step i j by rw [hs,mul_one]; exact (ih i).1.mpr hi)
          (Finset.single_le_sum (f := fun i => a n i * step i j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · intro h
      obtain ⟨i,hi,hs⟩ := predecessor h.le
      have e := (bounds hi (by rw [hs]; decide)).2 h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),hs,mul_one,(ih i).2 e]
      intro l _ ne
      by_contra nz
      have eq := (prop l nz).2 h
      unfold height at e eq
      split_ifs at * <;> omega


variable {C : Type*} [Category.{0} C] {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C]

/-- A labelling with the indicated fusion graph for the generator X. -/
structure Graph (k : Type) [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C]
    [FusionCategory k C] (r : ℕ) (X : C) where
  label : Fin (r+1) ≃ SimpleClass C
  zero : label 0 = fusionUnitClass k
  rule : ∀ i j, fusionMultiplicity k (label i).rep X (label j).rep = step i j

variable {X : C} (G : Graph k r X)

theorem Graph.support (n : ℕ) (i : J) :
    (0 < Module.finrank k ((G.label i).rep ⟶ tower X n) ↔ height n i ≤ n) ∧
    (height n i = n → Module.finrank k ((G.label i).rep ⟶ tower X n) = 1) := by
  let : Fintype (SimpleClass C) := Fintype.ofEquiv _ G.label
  apply walk (fun n i => Module.finrank k ((G.label i).rep ⟶ tower X n)) _ _ n i
  · intro j
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    rw [tower,finrank_hom_simple_simple k,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
    change (if G.label j = fusionUnitClass k then 1 else 0) = _
    simp only [← G.zero,Equiv.apply_eq_iff_eq]
  · intro m j
    change Module.finrank k ((G.label j).rep ⟶ (tensorRight X).obj (tower X m)) = _
    rw [hom_finrank_map_eq_sum_simples,← Equiv.sum_comp G.label]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (G.rule i j)

include G in
theorem Graph.covers : Covers (tower X (r+r)) := by
  intro j
  obtain ⟨i,rfl⟩ := G.label.surjective j
  have p := (G.support (r+r) i).1.mpr (by unfold height; split <;> omega)
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp p
  obtain ⟨g,hg⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
  exact ⟨⟨f,g,hg⟩⟩

include G in
theorem Graph.oneNew (n : ℕ) : OneNew k (tower X (n+2)) (tower X n) := by
  have p (i : J) (a : height (n+2) i ≤ n+2) (b : ¬ height n i ≤ n) :
      height (n+2) i = n+2 := by
    unfold height at *
    split_ifs at * <;> omega
  obtain ⟨i,hi⟩ : ∃ i : J, ∀ j : J, height (n+2) j = n+2 → j = i := by
    by_cases ex : ∃ i : J, height (n+2) i = n+2
    · obtain ⟨i,h⟩ := ex
      refine ⟨i,fun j t => ?_⟩
      unfold height at h t
      split_ifs at * <;> omega
    exact ⟨0,fun j t => (ex ⟨j,t⟩).elim⟩
  refine ⟨G.label i,fun j => ?_⟩
  obtain ⟨l,rfl⟩ := G.label.surjective j
  rw [(G.support _ _).1,(G.support n _).1]
  intro a
  by_cases b : height n l ≤ n
  · exact Or.inl b
  have e := p l a b
  exact Or.inr ⟨congrArg G.label (hi l e),(G.support _ _).2 e⟩

end CatLib.SlTwo.Tadpole
