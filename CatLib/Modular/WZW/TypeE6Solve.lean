/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:47:03 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Arc
public import CatLib.Modular.WZW.TypeE6Early

/-! # Both E₆ minuscule fusion rules on all alcove layers

At fixed level, solve both rows simultaneously in increasing secondary
size. Reversing an edge exchanges the two minuscule factors. The earlier
parents determine all other upper dimensions, including first-wall
vanishing. The horizontal branch through node one is handled by its
explicit highest tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "L" => Weight E₆ k
local notation "W" => Weight E₆ (k+1)

structure Layer (d : ℕ) : Prop where
  accurate (a : L) : E₆.level a.val ≤ d → Accurate a
  lower (a : L) : E₆.level a.val < d → ∀ s, Solved hk s a

theorem solved_layer (a : L) (l : Layer hk (E₆.level a.val)) : ∀ s, Solved hk s a := by
  induction a using WellFounded.induction (measure (size (k := k))).wf with
  | h a ih =>
    have da := l.accurate a le_rfl
    have prior (b : L) (h : E₆.level b.val = E₆.level a.val) (lt : size b < size a) :
        ∀ s, Solved hk s b := ih b lt (h.symm ▸ l)
    intro s m f e
    refine arc_row hk s a f e ?_
    intro x hx
    obtain ⟨i,hi⟩ := vector_difference_support hk s a f e x hx
    by_cases hn : i ∈ newIndices a s
    · exact Or.inl ⟨i,hn,hi⟩
    have hl := level_eq_add a x (s,i) hi
    rw [step_level] at hl
    have reverse (le : E₆.level x.val ≤ E₆.level a.val)
        (h : E₆.level x.val = E₆.level a.val → size x < size a) : False := by
      let c : L := ⟨x.val,le.trans a.property⟩
      have hc : Solved hk (!s) c := by
        rcases le.eq_or_lt with he|lt
        · exact prior c he (h he) _
        exact l.lower c lt _
      exact hx (reverse_zero hk s a f e da c (l.accurate c le) hc i hi)
    have hp : 0 ≤ stepLevel s i := by
      by_contra! ne
      exact reverse (by omega) (by intro he;omega)
    have hs : stepLevel s i = 0 → size a ≤ size x := by
      intro hz
      by_contra! ne
      exact reverse (by omega) (fun _ => ne)
    have hd : Known hk x := by
      by_cases hu : stepLevel s i = 1
      · obtain ⟨b,he,lt,hb⟩ := earlier_parent a x s i hi hu hn
        exact known_step hk (preferred x).1 b x (l.accurate b he.le) (prior b he lt _)
          (preferred x).2 hb (preferred_occurs hk b x hb)
      have hb := step_level_le (s,i)
      rw [step_level] at hb
      have eq : E₆.level x.val = E₆.level a.val := by omega
      let c : L := ⟨x.val,eq.le.trans a.property⟩
      exact known_interior hk c (l.accurate c eq.le)
    rcases gap_order a x s i hi hn with hlt|⟨rfl,rfl,h₀,h₂,h₃⟩
    · exact Or.inr ⟨outside_step s a x i hi hlt (gap_bound a x s i hi hp hs),
        edge_nonpos hk s a f e da x hd i hi⟩
    exact (hx (edge_zero hk true a f e da x hd 6 hi
      (six_occurs hk a x hi h₀ h₂ h₃ f e))).elim

theorem all_rows (a : L) : Accurate a ∧ ∀ s, Solved hk s a := by
  induction a using WellFounded.induction (measure (fun b : L => E₆.level b.val)).wf with
  | h a ih =>
    have l : Layer hk (E₆.level a.val) := by
      refine ⟨?_,fun c h => (ih c h).2⟩
      intro b hb
      by_cases h : E₆.level b.val = 0
      · have eq : b = Weight.vacuum _ _ := Subtype.ext (funext fun j =>
          Nat.eq_zero_of_le_zero ((E₆.coord_le_level b.val j).trans h.le))
        subst b
        unfold Accurate
        rw [probeValue_dimension (E₆.longestAction k)]
        exact (E₆.longestAction k).minuscule_dimension _ (by intro i; simp)
      obtain ⟨c,hc,he⟩ := label_step b (Nat.pos_of_ne_zero h)
      obtain ⟨dc,sc⟩ := ih c (show E₆.level c.val < E₆.level a.val by omega)
      exact accurate_step hk (preferred b).1 c b dc (sc _) (preferred b).2 hc
    exact ⟨l.accurate a le_rfl,solved_layer hk a l⟩

end CatLib.WZW.TypeE6
