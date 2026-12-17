/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:16:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordCoordinates
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Uniform bounds for matrix entries in words

In §6 of Hexagon 2612.01644v2 the blocks are images of simple objects.
Their images need not be simple. We only use a decomposition of each
word and norms on the fixed block hom spaces. In particular the trace
estimate and its reverse do not depend on the number of summands.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped NNReal MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C]
    {I : Type*} {A B D E : C}

/-- A finite presentation by chosen blocks, allowing repeated labels and the empty sum. -/
structure BlockFrame [Preadditive C] (F : I → C) (A : C) where
  size : ℕ
  label : Fin size → I
  ι : ∀ i, F (label i) ⟶ A
  π : ∀ i, A ⟶ F (label i)
  diag : ∀ i, ι i ≫ π i = 𝟙 _
  off : ∀ i j, i ≠ j → ι i ≫ π j = 0
  total : ∑ i, π i ≫ ι i = 𝟙 A

variable [FusionCategory k C]

/-- Uniform nonarchimedean estimates on the fixed block spaces. -/
structure BlockNorm (F : I → C) (p : PivotalStructure C) (v : AbsoluteValue k ℝ≥0) where
  q : ∀ ⦃i j : I⦄, (F i ⟶ F j) → ℝ≥0
  K : ℝ≥0
  one_le : 1 ≤ K
  nonarch : IsNonarchimedean v
  pos : ∀ {i j} (f : F i ⟶ F j), f ≠ 0 → 0 < q f
  zero : ∀ {i j}, q (0 : F i ⟶ F j) = 0
  add_le : ∀ {i j} (f g : F i ⟶ F j), q (f + g) ≤ max (q f) (q g)
  scalar : ∀ {i j} (a : k) (f : F i ⟶ F j), q (a • f) = v a * q f
  comp_le : ∀ {i j l} (f : F i ⟶ F j) (g : F j ⟶ F l), q (f ≫ g) ≤ K * (q f * q g)
  trace_le : ∀ {i j} (f : F i ⟶ F j) (g : F j ⟶ F i),
    v (comparisonTrace k p.iso (F i) (f ≫ g)) ≤ K * (q f * q g)
  test : ∀ {i j} (f : F i ⟶ F j), f ≠ 0 →
    ∃ g : F j ⟶ F i, 0 < q g ∧ q f * q g ≤ K * v (comparisonTrace k p.iso (F i) (f ≫ g))

/-- A choice of block frame on each word. -/
structure WordFrame (Word : C → Prop) (F : I → C) (p : PivotalStructure C)
    (v : AbsoluteValue k ℝ≥0) extends BlockNorm F p v where
  frame : ∀ ⦃A : C⦄, Word A → BlockFrame F A

variable {F : I → C} {Word : C → Prop} {p : PivotalStructure C} {v : AbsoluteValue k ℝ≥0}

namespace BlockFrame

variable (a : BlockFrame F A) (b : BlockFrame F B) (d : BlockFrame F D)

/-- One entry of the matrix of a morphism in the given frames. -/
def entry (f : A ⟶ B) (i : Fin a.size) (j : Fin b.size) :
    F (a.label i) ⟶ F (b.label j) := a.ι i ≫ f ≫ b.π j

theorem entry_comp (f : A ⟶ B) (g : B ⟶ D) (i : Fin a.size) (l : Fin d.size) :
    a.entry d (f ≫ g) i l = ∑ j, a.entry b f i j ≫ b.entry d g j l := by
  have h := congrArg (fun t => a.ι i ≫ f ≫ t ≫ g ≫ d.π l) b.total
  simpa only [entry, Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum,
    Category.id_comp] using h.symm

theorem eq_zero_of_entry (f : A ⟶ B) (h : ∀ i j, a.entry b f i j = 0) : f = 0 := by
  have e (i : Fin a.size) : a.ι i ≫ f = 0 := by
    rw [← Category.comp_id (a.ι i ≫ f), ← b.total, Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Category.assoc, Category.assoc (a.ι i) f, ← entry, h, Limits.zero_comp]
  rw [← Category.id_comp f, ← a.total, Preadditive.sum_comp]
  simp only [Category.assoc, e, Limits.comp_zero, Finset.sum_const_zero]

theorem trace_comp (p : PivotalStructure C) (f : A ⟶ B) (g : B ⟶ A) :
    comparisonTrace k p.iso A (f ≫ g) =
      ∑ i, ∑ j, comparisonTrace k p.iso (F (a.label i))
        (a.entry b f i j ≫ b.entry a g j i) := by
  have h := congrArg (fun t => comparisonTrace k p.iso A (t ≫ f ≫ g)) a.total
  simp only [Preadditive.sum_comp, map_sum, Category.id_comp] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc, comparisonTrace_cyclic, ← map_sum, ← entry_comp]
  simp only [entry, Category.assoc]

end BlockFrame

namespace WordFrame

variable (t : WordFrame Word F p v)
open scoped Classical

/-- The maximum over all entries, extended by zero outside the words. -/
def b (f : A ⟶ B) : ℝ≥0 :=
  if ha : Word A then
    if hb : Word B then
      Finset.univ.sup fun ij : Fin (t.frame ha).size × Fin (t.frame hb).size =>
        t.q ((t.frame ha).entry (t.frame hb) f ij.1 ij.2)
    else 0
  else 0

theorem b_le_iff (ha : Word A) (hb : Word B) (f : A ⟶ B) (r : ℝ≥0) :
    t.b f ≤ r ↔ ∀ i j, t.q ((t.frame ha).entry (t.frame hb) f i j) ≤ r := by
  simp only [b, dite_eq_left ha, dite_eq_left hb, Finset.sup_le_iff, Finset.mem_univ, forall_const,
    Prod.forall]

theorem entry_le_b (ha : Word A) (hb : Word B) (f : A ⟶ B)
    (i : Fin (t.frame ha).size) (j : Fin (t.frame hb).size) :
    t.q ((t.frame ha).entry (t.frame hb) f i j) ≤ t.b f :=
  (t.b_le_iff ha hb f _).mp le_rfl i j

/-- Coordinate control of a sum is independent of the number of terms. -/
theorem q_sum_le {i j : I} {ι : Type*} [Fintype ι] (f : ι → (F i ⟶ F j)) (r : ℝ≥0)
    (h : ∀ x, t.q (f x) ≤ r) : t.q (∑ x, f x) ≤ r := by
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => simp [t.zero]
  | @insert x u hx ih =>
    rw [Finset.sum_insert hx]
    exact (t.add_le _ _).trans (max_le (h x) ih)

theorem b_zero (ha : Word A) (hb : Word B) : t.b (0 : A ⟶ B) = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [t.b_le_iff ha hb]
  simp [BlockFrame.entry, t.zero]

theorem exists_entry_ne_zero (ha : Word A) (hb : Word B) (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ i j, (t.frame ha).entry (t.frame hb) f i j ≠ 0 := by
  by_contra! h
  exact hf ((t.frame ha).eq_zero_of_entry (t.frame hb) f h)

theorem b_pos (ha : Word A) (hb : Word B) (f : A ⟶ B) (hf : f ≠ 0) : 0 < t.b f := by
  obtain ⟨i, j, h⟩ := t.exists_entry_ne_zero ha hb f hf
  exact (t.pos _ h).trans_le (t.entry_le_b ha hb f i j)

theorem exists_max_entry (ha : Word A) (hb : Word B) (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ i j, t.b f = t.q ((t.frame ha).entry (t.frame hb) f i j) := by
  obtain ⟨i, j, _⟩ := t.exists_entry_ne_zero ha hb f hf
  have h := Finset.exists_mem_eq_sup Finset.univ ⟨(i,j), Finset.mem_univ _⟩
    (fun ij => t.q ((t.frame ha).entry (t.frame hb) f ij.1 ij.2))
  obtain ⟨⟨u,w⟩, _, e⟩ := h
  exact ⟨u, w, by simpa only [b, dite_eq_left ha, dite_eq_left hb] using e⟩

theorem b_add_le (ha : Word A) (hb : Word B) (f g : A ⟶ B) :
    t.b (f + g) ≤ max (t.b f) (t.b g) := by
  rw [t.b_le_iff ha hb]
  intro i j
  simp only [BlockFrame.entry, Preadditive.add_comp, Preadditive.comp_add]
  exact (t.add_le _ _).trans (max_le_max (t.entry_le_b ha hb f i j) (t.entry_le_b ha hb g i j))

theorem b_scalar (ha : Word A) (hb : Word B) (a : k) (f : A ⟶ B) :
    t.b (a • f) = v a * t.b f := by
  have h (i j) : t.q ((t.frame ha).entry (t.frame hb) (a • f) i j) =
      v a * t.q ((t.frame ha).entry (t.frame hb) f i j) := by
    rw [BlockFrame.entry, Linear.smul_comp, Linear.comp_smul, t.scalar]
    rfl
  apply le_antisymm
  · rw [t.b_le_iff ha hb]
    intro i j
    rw [h]
    exact mul_le_mul_right (t.entry_le_b ha hb f i j) _
  · by_cases hf : f = 0
    · simp [hf, t.b_zero ha hb]
    obtain ⟨i, j, e⟩ := t.exists_max_entry ha hb f hf
    rw [e, ← h]
    exact t.entry_le_b ha hb _ i j

theorem b_comp_le (ha : Word A) (hb : Word B) (hd : Word D) (f : A ⟶ B) (g : B ⟶ D) :
    t.b (f ≫ g) ≤ t.K * (t.b f * t.b g) := by
  rw [t.b_le_iff ha hd]
  intro i l
  rw [BlockFrame.entry_comp _ (t.frame hb)]
  apply t.q_sum_le
  intro j
  exact (t.comp_le _ _).trans (mul_le_mul_right
    (mul_le_mul' (t.entry_le_b ha hb f i j) (t.entry_le_b hb hd g j l)) _)

private theorem v_sum_le {ι : Type*} [Fintype ι] (f : ι → k) (r : ℝ≥0)
    (h : ∀ x, v (f x) ≤ r) (hv : IsNonarchimedean v) : v (∑ x, f x) ≤ r := by
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [Finset.sum_insert hx]
    exact (hv _ _).trans (max_le (h x) ih)

theorem b_trace_le (ha : Word A) (hb : Word B) (f : A ⟶ B) (g : B ⟶ A) :
    v (comparisonTrace k p.iso A (f ≫ g)) ≤ t.K * (t.b f * t.b g) := by
  rw [BlockFrame.trace_comp (t.frame ha) (t.frame hb)]
  refine v_sum_le _ _ (fun i => v_sum_le _ _ (fun j => ?_) t.nonarch) t.nonarch
  exact (t.trace_le _ _).trans (mul_le_mul_right
    (mul_le_mul' (t.entry_le_b ha hb f i j) (t.entry_le_b hb ha g j i)) _)

/-- An opposite map with one nonzero block has exactly the norm of that block. -/
theorem b_single (ha : Word A) (hb : Word B)
    (i : Fin (t.frame ha).size) (j : Fin (t.frame hb).size)
    (x : F ((t.frame ha).label i) ⟶ F ((t.frame hb).label j)) :
    t.b ((t.frame ha).π i ≫ x ≫ (t.frame hb).ι j) = t.q x := by
  have h : (t.frame ha).entry (t.frame hb) ((t.frame ha).π i ≫ x ≫ (t.frame hb).ι j) i j = x := by
    simp only [BlockFrame.entry, Category.assoc, (t.frame hb).diag, Category.comp_id]
    rw [← Category.assoc, (t.frame ha).diag, Category.id_comp]
  apply le_antisymm
  · rw [t.b_le_iff ha hb]
    intro u w
    by_cases hu : u = i
    · subst u
      by_cases hw : j = w
      · subst w; rw [h]
      rw [BlockFrame.entry, Category.assoc, Category.assoc, (t.frame hb).off _ _ hw]
      simp [t.zero]
    simp only [BlockFrame.entry, Category.assoc]
    rw [← Category.assoc, (t.frame ha).off _ _ hu, Limits.zero_comp]
    simp [t.zero]
  · simpa only [h] using t.entry_le_b ha hb ((t.frame ha).π i ≫ x ≫ (t.frame hb).ι j) i j

/-- One maximizing entry supplies a test for the entire word. -/
theorem b_test (ha : Word A) (hb : Word B) (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ g : B ⟶ A, 0 < t.b g ∧
      t.b f * t.b g ≤ t.K * v (comparisonTrace k p.iso A (f ≫ g)) := by
  obtain ⟨i, j, h⟩ := t.exists_max_entry ha hb f hf
  have hn : (t.frame ha).entry (t.frame hb) f i j ≠ 0 := by
    intro e
    rw [e, t.zero] at h
    exact (t.b_pos ha hb f hf).ne' h
  obtain ⟨x, hx, hfx⟩ := t.test _ hn
  refine ⟨(t.frame hb).π j ≫ x ≫ (t.frame ha).ι i, ?_⟩
  rw [t.b_single hb ha, h]
  refine ⟨hx, ?_⟩
  rw [← Category.assoc, ← Category.assoc, comparisonTrace_cyclic]
  simpa only [BlockFrame.entry, Category.assoc] using hfx

/-- Pass to the word estimates with any larger common bound. The tensor
estimate and the bounds on lifts are the two remaining estimates of (6.2). -/
def toWordCoordinates {s : WordMoves Word} (L : ℝ≥0) (hL : t.K ≤ L)
    (good_le : ∀ {A B} {f : A ⟶ B}, s.good f → t.b f ≤ L)
    (cup : ∀ {A}, Word A → s.good (η_ A (Aᘁ)))
    (eval : ∀ {A}, Word A → s.good (ε_ A (Aᘁ)))
    (leftInv : ∀ {A}, Word A → s.good (λ_ A).inv)
    (right : ∀ {A}, Word A → s.good (ρ_ A).hom)
    (rightInv : ∀ {A}, Word A → s.good (ρ_ A).inv)
    (cap : ∀ {A}, Word A → s.good (pivotalCap p A))
    (tensor_le : ∀ {A B D E}, Word A → Word B → Word D → Word E →
      ∀ (f : A ⟶ B) (g : D ⟶ E), t.b (f ⊗ₘ g) ≤ L * (t.b f * t.b g)) :
    WordCoordinates s p v where
  b := fun {_ _} f => t.b f
  K := L
  one_le := t.one_le.trans hL
  pos := t.b_pos
  zero := t.b_zero
  add_le := t.b_add_le
  scalar := t.b_scalar
  good_le := good_le
  cup := cup
  eval := eval
  leftInv := leftInv
  right := right
  rightInv := rightInv
  cap := cap
  comp_le := fun ha hb hd f g => (t.b_comp_le ha hb hd f g).trans (mul_le_mul_left hL _)
  tensor_le := tensor_le
  trace_le := fun ha hb f g => (t.b_trace_le ha hb f g).trans (mul_le_mul_left hL _)
  test := by
    intro A B ha hb f hf
    obtain ⟨g, hg, h⟩ := t.b_test ha hb f hf
    exact ⟨g, hg, h.trans (mul_le_mul_left hL _)⟩

end WordFrame
end CatLib.Frobenius
