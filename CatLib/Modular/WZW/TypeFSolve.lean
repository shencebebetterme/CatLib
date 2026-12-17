/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:25:05 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFRows
public import CatLib.Modular.WZW.TypeFEarly

/-! # Solving the F₄ vector rule layer by layer

A dominant label has a predecessor of level one less. On each fixed
level we order the rows by height. An already solved predecessor fixes
the dimension of the new target, even on the first wall because the
corresponding highest vector actually occurs.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight F₄ k
local notation "W" => Weight F₄ (k+1)

private theorem critical_up (a : L) (ha : critical a) (x : W) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val + 1)
    (h₀ : i ≠ 0) (h₇ : i ≠ 7) : i = 1 := by
  have e₁ : (x.val 1 : ℤ) = (a.val 1 : ℤ) + eps i 1 := congrFun h 1
  have e₂ : (x.val 2 : ℤ) = (a.val 2 : ℤ) + eps i 2 := congrFun h 2
  rw [eps_table] at e₁ e₂
  unfold critical at ha
  rcases (eps_level_one_iff i).mp (level_rise a x i h hp) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp at e₁ e₂ ⊢ <;> omega

theorem solved_critical (a : L) (l : Layer hk (F₄.level a.val))
    (prior : ∀ c : L, F₄.level c.val = F₄.level a.val → size c < size a → Solved hk c)
    (ha : critical a) : Solved hk a := by
  by_cases hx : a.val 0 = 0
  · have eq : a = vector hk := by
      apply Subtype.ext
      ext i
      change Fin 4 at i
      unfold critical at ha
      fin_cases i <;> simp [vector] <;> omega
    subst a
    exact solved_vector hk l
  obtain ⟨b,hb,hl,he⟩ := critical_parent a ha (Nat.pos_of_ne_zero hx)
  have lb : Layer hk (F₄.level b.val) := hl.symm ▸ l
  have sb : Solved hk b := solved_special hk b lb hb
  refine solved_pair hk a l prior 7 (by rw [eps_level]; rfl)
    (fun x i h hp => (critical_horizontal a ha x i h hp).2.2) ?_
  intro x i h hp h₀ h₇
  obtain rfl := critical_up a ha x i h hp h₀ h₇
  have hi := h.trans he
  refine ⟨known_step hk b x (l.accurate b hl.le) sb 3 hi ?_,Or.inr ?_⟩
  · exact fun {_} f e => early_occurs hk b x 3 hi
      (Or.inr (Or.inr (Or.inr ⟨rfl,hb.2.2,hb.1,hb.2.1⟩))) f e
  exact fun {_} f e => early_occurs hk a x 1 h (Or.inr (Or.inl ⟨rfl,ha.1⟩)) f e

private def lastIndex (a : L) : Fin 12 :=
  if a.val 3 = 1 then 1 else if a.val 3 = 0 ∧ a.val 2 = 1 then 2 else 0

private theorem later (a : L) (ha : ¬ critical a) (x : W) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val + 1)
    (h₀ : i ≠ 0) (hj : i ≠ lastIndex a) :
    i ∉ newIndices a ∧ position a.val i < position a.val (lastIndex a) := by
  have hm : F₄.signedLevel (eps (lastIndex a)) = 1 := by
    unfold lastIndex
    split_ifs <;> rw [eps_level] <;> rfl
  refine ⟨?_,position_lt a.val ?_ hm (level_rise a x i h hp)⟩
  · unfold critical at ha
    unfold lastIndex at hj
    unfold newIndices
    split_ifs at * <;> simp_all
  have e : (x.val 3 : ℤ) = (a.val 3 : ℤ) + eps i 3 := congrFun h 3
  rw [eps_table] at e
  unfold lastIndex at hj ⊢
  split_ifs at * <;> try omega
  have hi : i ≠ 1 := by
    rintro rfl
    norm_num at e
    omega
  omega

theorem solved_layer (a : L) (l : Layer hk (F₄.level a.val)) : Solved hk a := by
  induction a using WellFounded.induction (measure (size (k := k))).wf with
  | h a ih =>
    have prior (c : L) (h : F₄.level c.val = F₄.level a.val) (lt : size c < size a) :
        Solved hk c := ih c lt (h.symm ▸ l)
    by_cases ha : critical a
    · exact solved_critical hk a l prior ha
    refine solved_pair hk a l prior (lastIndex a) ?_ ?_ ?_
    · unfold lastIndex
      split_ifs <;> rw [eps_level] <;> rfl
    · intro x i h hp
      have g := position_lower a.val i (by have := level_horizontal a x i h hp; omega)
      have := position_order a.val
      unfold lastIndex
      split_ifs <;> omega
    intro x i h hp h₀ hj
    obtain ⟨hn,hs⟩ := later a ha x i h hp h₀ hj
    obtain ⟨b,j,hl,lt,e,hnj,he⟩ := earlier_parent a x i h hp hn
    refine ⟨known_step hk b x (l.accurate b hl.le) (prior b hl lt) j e ?_,Or.inl hs⟩
    intro m f d
    apply early_occurs hk b x j e _ f d
    unfold newIndices at hnj
    split_ifs at hnj <;> simp at hnj <;> grind

theorem all_rows (a : L) : Accurate a ∧ Solved hk a := by
  induction a using WellFounded.induction (measure (fun b : L => F₄.level b.val)).wf with
  | h a ih =>
    have l : Layer hk (F₄.level a.val) := by
      refine ⟨?_,fun c h => (ih c h).2⟩
      intro b hb
      by_cases h : F₄.level b.val = 0
      · have eq : b = Weight.vacuum _ _ := Subtype.ext (funext fun j =>
          Nat.eq_zero_of_le_zero ((F₄.coord_le_level b.val j).trans h.le))
        subst b
        unfold Accurate
        rw [probeValue_dimension (F₄.longestAction k)]
        exact (F₄.longestAction k).minuscule_dimension _ (by intro i; simp)
      obtain ⟨c,i,hc,he⟩ := label_step b (Nat.pos_of_ne_zero h)
      obtain ⟨dc,sc⟩ := ih c (show F₄.level c.val < F₄.level a.val by omega)
      exact accurate_step hk c b dc sc (true,i) hc
    exact ⟨l.accurate a le_rfl,solved_layer hk a l⟩

end CatLib.WZW.TypeF
