/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:37 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFArc
public import CatLib.Modular.WZW.TypeFResidual

/-! # F₄ vector products at a fixed level

With all lower rows solved, the dimensions on the current layer are
known. A horizontal step contributes a nonpositive difference. In the
special family, the negative horizontal step lies on the other side of
the separating arc. The vector square uses its own four-point test.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight F₄ k
local notation "W" => Weight F₄ (k+1)

structure Layer (d : ℕ) : Prop where
  accurate (a : L) : F₄.level a.val ≤ d → Accurate a
  lower (a : L) : F₄.level a.val < d → Solved hk a

theorem solved_special (a : L) (l : Layer hk (F₄.level a.val)) (ha : special a) :
    Solved hk a := by
  intro m f e x
  have da := l.accurate a le_rfl
  refine arc_row hk a 3 (by rw [eps_level]; rfl) f e ?_ x
  intro w hw
  rcases vector_difference_support hk a f e w hw with rfl|⟨⟨s,i⟩,h⟩
  · exact Or.inr ⟨outside_self _ _,diagonal_nonpos hk a f e da⟩
  cases s with
  | false =>
    obtain ⟨c,rfl,le,_,hc⟩ := negative_interior a w i h
    rcases le.eq_or_lt with eq|lt
    · obtain rfl := special_down a ha (closedLabel c) i h eq
      exact Or.inr ⟨outside_nine a ha c hc,edge_nonpos hk a f e da _
        (known_interior hk _ (l.accurate c le)) (false,9) h⟩
    exact (hw (reverse_zero hk a f e da c (l.accurate c le) (l.lower c lt) i h)).elim
  | true =>
    rcases level_step a w i h with hor|up
    · let c : L := ⟨w.val,hor.le.trans a.property⟩
      have lt : 3 < i := by have := level_horizontal a w i h hor; omega
      exact Or.inr ⟨outside_step a _ w i h (position_lower a.val i lt),
        edge_nonpos hk a f e da w (known_interior hk c (l.accurate c hor.le)) (true,i) h⟩
    exact Or.inl ⟨i,special_up a ha w i h up,h⟩

theorem solved_vector (l : Layer hk (F₄.level (V).val)) : Solved hk (V) := by
  intro m f e x
  have h := closed_balancing hk (V) (V) f e
  obtain ⟨hr,hi⟩ := twist_tests hk (V) (V) f (vector_character hk) h
  have hc : critical (V) := by simp [critical,vector]
  refine residual_zero hk (probeDifference hk (V) (V) f) (ratio (V))
    (ratio_self _) (ratio_step _) ?_ ?_ hr hi ?_ x
  · intro w hw
    rcases vector_difference_support hk (V) f e w hw with h|⟨⟨s,i⟩,h⟩
    · exact Or.inl h
    cases s with
    | false =>
      obtain ⟨c,rfl,le,lt,_⟩ := negative_interior (V) w i h
      have hl : F₄.level c.val < F₄.level (V).val := by
        rw [vector_level]
        rw [vector_level,level_eq] at le
        simp [size,vector] at lt
        rw [level_eq]
        have u : c.val 0 = 0 := by omega
        have v : c.val 1 = 0 := by omega
        have w : c.val 2 = 0 := by omega
        omega
      exact (hw (reverse_zero hk (V) f e (l.accurate _ le_rfl) c
        (l.accurate _ le) (l.lower _ hl) i h)).elim
    | true =>
      right
      refine ⟨i,?_,h⟩
      rcases level_step (V) w i h with hor|up
      · have := (critical_horizontal (V) hc w i h hor).1
        simp [vector] at this
      have h' (j : Fin 4) : (w.val j : ℤ) = ((V).val j : ℤ) + eps i j := congrFun h j
      have h₁ := h' 1
      have h₂ := h' 2
      rw [eps_table] at h₁ h₂
      rcases (eps_level_one_iff i).mp (level_rise (V) w i h up) with
        rfl|rfl|rfl|rfl|rfl|rfl <;> simp [vector] at h₁ h₂ ⊢
  · exact probeDifference_sum hk (V) (V) f e (vector_character hk) (F₄.one_mem_probeSpace k)
  have e' := probeDifference_sum hk (V) (V) f e (vector_character hk)
    (mem_probeSpace (V) (vector_character hk))
  simp_rw [vector_probe] at e'
  exact e'

/-- A row for which negative directions are already known and at most
two upward steps still require an independent test. -/
theorem solved_pair (a : L) (l : Layer hk (F₄.level a.val))
    (prior : ∀ c : L, F₄.level c.val = F₄.level a.val → size c < size a → Solved hk c)
    (j : Fin 12) (hj : F₄.signedLevel (eps j) = 1)
    (hor : ∀ (x : W) (i : Fin 12), x.degree = a.degree + eps i →
      F₄.level x.val = F₄.level a.val → position a.val i < position a.val j)
    (up : ∀ (x : W) (i : Fin 12), x.degree = a.degree + eps i →
      F₄.level x.val = F₄.level a.val + 1 → i ≠ 0 → i ≠ j →
      Known hk x ∧ (position a.val i < position a.val j ∨
        ∀ {m : ℕ} (f : Fin m → W)
          (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun t => (f t).closedModule hk),
          ∃ t, f t = x)) :
    Solved hk a := by
  intro m f e x
  have da := l.accurate a le_rfl
  refine arc_row hk a j hj f e ?_ x
  intro w hw
  rcases vector_difference_support hk a f e w hw with rfl|⟨⟨s,i⟩,h⟩
  · exact Or.inr ⟨outside_self _ _,diagonal_nonpos hk a f e da⟩
  cases s with
  | false =>
    obtain ⟨c,rfl,le,lt,_⟩ := negative_interior a w i h
    have sol : Solved hk c := by
      rcases le.eq_or_lt with eq|hl
      · exact prior c eq lt
      exact l.lower c hl
    exact (hw (reverse_zero hk a f e da c (l.accurate c le) sol i h)).elim
  | true =>
    by_cases hh : i = 0 ∨ i = j
    · exact Or.inl ⟨i,hh,h⟩
    right
    rcases level_step a w i h with e'|e'
    · let c : L := ⟨w.val,e'.le.trans a.property⟩
      exact ⟨outside_step a j w i h (hor w i h e'),edge_nonpos hk a f e da w
        (known_interior hk c (l.accurate c e'.le)) (true,i) h⟩
    obtain ⟨known,hlt|ho⟩ := up w i h e' (not_or.mp hh).1 (not_or.mp hh).2
    · exact ⟨outside_step a j w i h hlt,edge_nonpos hk a f e da w known (true,i) h⟩
    exact (hw (edge_zero hk a f e da w known (true,i) h (ho f e))).elim

end CatLib.WZW.TypeF
