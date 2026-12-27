/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/GeneratorRelations, Lemmas/TemperleyLieb/Rank.
-/
module

public import CatLib.TemperleyLieb.CupCap
public import CatLib.TemperleyLieb.Diagram
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relations between cup–cap pairings

The cup–cap pairing at a given position is unique; juxtaposition with identity strands moves it;
and the last two cup–cap pairings satisfy the Temperley–Lieb relations at the level of pairings
and loop counts.
-/

namespace CatLib.TemperleyLieb

open Sum

section

variable {n : ℕ}

/-- A cup–cap pairing at a given position is determined by that position. -/
theorem IsCupCapAt.eq {u v : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    (hv : IsPairing v ∅) {i : ℕ} (h : IsCupCapAt u i) (h' : IsCupCapAt v i) : u = v := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  obtain ⟨_, h1', h2', h3'⟩ := h'
  have e1 : u (inl ⟨i + 1, hi⟩) = v (inl ⟨i + 1, hi⟩) := by
    rw [← h1, hu.1, h1, ← h1', hv.1]
  have e2 : u (inr ⟨i + 1, hi⟩) = v (inr ⟨i + 1, hi⟩) := by
    rw [← h2, hu.1, h2, ← h2', hv.1]
  funext w
  rcases w with k | k
  · by_cases hk : (k : ℕ) = i
    · subst hk
      exact h1.trans h1'.symm
    · by_cases hk' : (k : ℕ) = i + 1
      · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
        rw [this]
        exact e1
      · rw [h3 k hk hk', h3' k hk hk']
  · by_cases hk : (k : ℕ) = i
    · subst hk
      exact h2.trans h2'.symm
    · by_cases hk' : (k : ℕ) = i + 1
      · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
        rw [this]
        exact e2
      · rw [← h3 k hk hk', hu.1, h3 k hk hk', ← h3' k hk hk', hv.1]

/-- Identity strands placed to the right of a cup–cap pairing: a cup–cap pairing at the same
position. -/
theorem IsCupCapAt.tensorPartner_idPartner {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} {i : ℕ}
    (h : IsCupCapAt u i) (b : ℕ) : IsCupCapAt (tensorPartner u (idPartner b)) i := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, ?_, fun k hk hk' => ?_⟩
  · have := tensorPartner_apply u (idPartner b) (inl (inl ⟨i, by omega⟩))
    rw [Sum.map_inl, h1] at this
    exact this
  · have := tensorPartner_apply u (idPartner b) (inl (inr ⟨i, by omega⟩))
    rw [Sum.map_inl, h2] at this
    exact this
  · induction k using Fin.addCases with
    | left k =>
      have := tensorPartner_apply u (idPartner b) (inl (inl k))
      rw [Sum.map_inl, h3 k (by simpa using hk) (by simpa using hk')] at this
      exact this
    | right k =>
      exact tensorPartner_apply u (idPartner b) (inr (inl k))

/-- Identity strands placed to the left of a cup–cap pairing: a cup–cap pairing at the shifted
position. -/
theorem IsCupCapAt.idPartner_tensorPartner {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} {i : ℕ}
    (h : IsCupCapAt u i) (a : ℕ) : IsCupCapAt (tensorPartner (idPartner a) u) (a + i) := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, ?_, fun k hk hk' => ?_⟩
  · have := tensorPartner_apply (idPartner a) u (inr (inl ⟨i, by omega⟩))
    rw [Sum.map_inr, h1] at this
    exact this
  · have := tensorPartner_apply (idPartner a) u (inr (inr ⟨i, by omega⟩))
    rw [Sum.map_inr, h2] at this
    exact this
  · induction k using Fin.addCases with
    | left k =>
      exact tensorPartner_apply (idPartner a) u (inl (inl k))
    | right k =>
      have := tensorPartner_apply (idPartner a) u (inr (inl k))
      rw [Sum.map_inr, h3 k (by simp at hk; omega) (by simp at hk'; omega)] at this
      exact this

end

/-- The cup–cap pairing on two strands: the two bottom points are joined, and so are the two top
points. -/
def capCup : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 :=
  Sum.map Fin.rev Fin.rev

/-- `capCup` is a pairing of all the ends. -/
theorem isPairing_capCup : IsPairing capCup ∅ := by
  refine ⟨by decide, fun w => ?_⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  revert w
  decide

/-- `capCup` has its cap and cup at position `0`. -/
theorem isCupCapAt_capCup : IsCupCapAt capCup 0 := by
  refine ⟨by decide, rfl, rfl, fun k hk hk' => ?_⟩
  omega

/-- Stacking a cup–cap pairing on itself closes one loop and gives it back. -/
theorem IsCupCapAt.stack_self {n : ℕ} {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    {i : ℕ} (h : IsCupCapAt u i) : stack u u = (u, 1) := by
  obtain ⟨h1, h2⟩ := stack_cupCap hu hu h (fun hi => by obtain ⟨_, _, h2, _⟩ := h; exact h2)
  exact Prod.ext h2 h1

/-- The last two cup–cap pairings on `n + 3` strands satisfy the braid-like relations
`u v u = u` and `v u v = v`, and no loop is closed on the way. -/
theorem stack_cupCap_braid {n : ℕ}
    {u v : Fin (n + 3) ⊕ Fin (n + 3) → Fin (n + 3) ⊕ Fin (n + 3)}
    (hu : IsPairing u ∅) (hv : IsPairing v ∅) (h : IsCupCapAt u (n + 1)) (h' : IsCupCapAt v n) :
    ((stack u v).2 = 0 ∧ stack (stack u v).1 u = (u, 0)) ∧
      ((stack v u).2 = 0 ∧ stack (stack v u).1 v = (v, 0)) := by
  have hT1 : IsPairing (tensorPartner (idPartner 1) capCup) ∅ :=
    isPairing_tensorPartner (isPairing_idPartner 1) isPairing_capCup
  have hT2 : IsPairing (tensorPartner capCup (idPartner 1)) ∅ :=
    isPairing_tensorPartner isPairing_capCup (isPairing_idPartner 1)
  have hI := isPairing_idPartner n
  obtain ⟨i0, i1⟩ := stack_idPartner_left hI
  have hU : u = tensorPartner (idPartner n) (tensorPartner (idPartner 1) capCup) :=
    IsCupCapAt.eq hu (isPairing_tensorPartner hI hT1) h
      ((isCupCapAt_capCup.idPartner_tensorPartner 1).idPartner_tensorPartner n)
  have hV : v = tensorPartner (idPartner n) (tensorPartner capCup (idPartner 1)) :=
    IsCupCapAt.eq hv (isPairing_tensorPartner hI hT2) h'
      ((isCupCapAt_capCup.tensorPartner_idPartner 1).idPartner_tensorPartner n)
  have d1 : (stack (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).2 = 0 := by decide
  have d2 : stack (stack (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).1
      (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) =
      (tensorPartner (idPartner 1) capCup, 0) := by decide
  have d3 : (stack (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).2 = 0 := by decide
  have d4 : stack (stack (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).1
      (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) =
      (tensorPartner capCup (idPartner 1), 0) := by decide
  subst hU hV
  constructor
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hI hI hT1 hT2
    rw [i0, d1] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner hI hI (isPairing_stack hT1 hT2) hT1
    rw [i0, d2] at b1
    rw [i1, d2] at b2
    exact Prod.ext b2 b1
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hI hI hT2 hT1
    rw [i0, d3] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner hI hI (isPairing_stack hT2 hT1) hT2
    rw [i0, d4] at b1
    rw [i1, d4] at b2
    exact Prod.ext b2 b1

/-- Two identity strands placed to the right, one after the other, are the same as two at once. -/
theorem tensorPartner_idPartner_one_one {n : ℕ} (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n) :
    tensorPartner (tensorPartner f (idPartner 1)) (idPartner 1) =
      tensorPartner f (idPartner 2) := by
  have hc : ∀ x : Fin (n + 1 + 1) ⊕ Fin (n + 1 + 1), assocCast n n 1 1 1 1 x = x := by
    rintro (i | j) <;> rfl
  funext w
  have := assocCast_tensorPartner f (idPartner 1) (idPartner 1) w
  rw [hc, hc, tensorPartner_idPartner] at this
  exact this

/-- The last cup–cap pairing on `n + 2` strands commutes with every pairing of the first `n`
strands extended by two identity strands, and no loop is closed. -/
theorem stack_cupCap_comm {n : ℕ} {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hf : IsPairing f ∅)
    {u : Fin (n + 1 + 1) ⊕ Fin (n + 1 + 1) → Fin (n + 1 + 1) ⊕ Fin (n + 1 + 1)}
    (hu : IsPairing u ∅) (h : IsCupCapAt u n) :
    stack (tensorPartner (tensorPartner f (idPartner 1)) (idPartner 1)) u =
        (tensorPartner f capCup, 0) ∧
      stack u (tensorPartner (tensorPartner f (idPartner 1)) (idPartner 1)) =
        (tensorPartner f capCup, 0) := by
  have hI := isPairing_idPartner n
  have hI2 := isPairing_idPartner 2
  have hU : u = tensorPartner (idPartner n) capCup :=
    IsCupCapAt.eq hu (isPairing_tensorPartner hI isPairing_capCup) h
      (isCupCapAt_capCup.idPartner_tensorPartner n)
  subst hU
  rw [tensorPartner_idPartner_one_one]
  constructor
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hf hI hI2 isPairing_capCup
    rw [(stack_idPartner_right hf).1, (stack_idPartner_left isPairing_capCup).1] at a1
    rw [(stack_idPartner_right hf).2, (stack_idPartner_left isPairing_capCup).2] at a2
    exact Prod.ext a2 a1
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hI hf isPairing_capCup hI2
    rw [(stack_idPartner_left hf).1, (stack_idPartner_right isPairing_capCup).1] at a1
    rw [(stack_idPartner_left hf).2, (stack_idPartner_right isPairing_capCup).2] at a2
    exact Prod.ext a2 a1

/-- Two cup–cap pairings at neighbouring positions satisfy the braid-like relations `u v u = u`
and `v u v = v`, and no loop is closed on the way. -/
theorem stack_cupCap_braid_general {n i : ℕ} {u v : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hu : IsPairing u ∅) (hv : IsPairing v ∅) (h : IsCupCapAt u (i + 1)) (h' : IsCupCapAt v i) :
    ((stack u v).2 = 0 ∧ stack (stack u v).1 u = (u, 0)) ∧
      ((stack v u).2 = 0 ∧ stack (stack v u).1 v = (v, 0)) := by
  obtain ⟨b, rfl⟩ : ∃ b, n = i + 3 + b := by
    obtain ⟨hi, -⟩ := h
    exact ⟨n - (i + 3), by omega⟩
  have hT1 : IsPairing (tensorPartner (idPartner 1) capCup) ∅ :=
    isPairing_tensorPartner (isPairing_idPartner 1) isPairing_capCup
  have hT2 : IsPairing (tensorPartner capCup (idPartner 1)) ∅ :=
    isPairing_tensorPartner isPairing_capCup (isPairing_idPartner 1)
  have hI := isPairing_idPartner i
  have hIb := isPairing_idPartner b
  obtain ⟨i0, i1⟩ := stack_idPartner_left hIb
  have hu0 : IsPairing (tensorPartner (idPartner i) (tensorPartner (idPartner 1) capCup)) ∅ :=
    isPairing_tensorPartner hI hT1
  have hv0 : IsPairing (tensorPartner (idPartner i) (tensorPartner capCup (idPartner 1))) ∅ :=
    isPairing_tensorPartner hI hT2
  have cu0 : IsCupCapAt (tensorPartner (idPartner i) (tensorPartner (idPartner 1) capCup))
      (i + 1) := (isCupCapAt_capCup.idPartner_tensorPartner 1).idPartner_tensorPartner i
  have cv0 : IsCupCapAt (tensorPartner (idPartner i) (tensorPartner capCup (idPartner 1))) i :=
    (isCupCapAt_capCup.tensorPartner_idPartner 1).idPartner_tensorPartner i
  obtain ⟨⟨B1, B2⟩, B3, B4⟩ := stack_cupCap_braid (n := i) hu0 hv0 cu0 cv0
  have hU : u = tensorPartner (tensorPartner (idPartner i) (tensorPartner (idPartner 1) capCup))
      (idPartner b) :=
    IsCupCapAt.eq hu (isPairing_tensorPartner hu0 hIb) h (cu0.tensorPartner_idPartner b)
  have hV : v = tensorPartner (tensorPartner (idPartner i) (tensorPartner capCup (idPartner 1)))
      (idPartner b) :=
    IsCupCapAt.eq hv (isPairing_tensorPartner hv0 hIb) h' (cv0.tensorPartner_idPartner b)
  subst hU hV
  constructor
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hu0 hv0 hIb hIb
    rw [i0, B1] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner (isPairing_stack hu0 hv0) hu0 hIb hIb
    rw [i0, B2] at b1
    rw [i1, B2] at b2
    exact Prod.ext b2 b1
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hv0 hu0 hIb hIb
    rw [i0, B3] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner (isPairing_stack hv0 hu0) hv0 hIb hIb
    rw [i0, B4] at b1
    rw [i1, B4] at b2
    exact Prod.ext b2 b1

/-- A pairing `w` with an arc joining the top points `i`, `i + 1` is recovered, with no closed
loop, by stacking on it first a neighbouring cup–cap pairing `v` and then the cup–cap pairing `u`
at `i`: in the Temperley–Lieb algebra, `w = u v w` without any power of the loop value. -/
theorem stack_stack_cupCap_of_arc {l n i j : ℕ} {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) {u v : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    (hv : IsPairing v ∅) (h : IsCupCapAt u i) (h' : IsCupCapAt v j) (hij : j = i + 1 ∨ i = j + 1)
    (hwi : ∀ hi : i + 1 < n, w (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩) :
    (stack w v).2 = 0 ∧ stack (stack w v).1 u = (w, 0) := by
  have B : ((stack u v).2 = 0 ∧ stack (stack u v).1 u = (u, 0)) ∧ (stack v u).2 = 0 := by
    rcases hij with rfl | rfl
    · obtain ⟨⟨-, -⟩, b3, b4⟩ := stack_cupCap_braid_general hv hu h' h
      obtain ⟨⟨b1, -⟩, -, -⟩ := stack_cupCap_braid_general hv hu h' h
      exact ⟨⟨b3, b4⟩, b1⟩
    · obtain ⟨⟨b1, b2⟩, b3, -⟩ := stack_cupCap_braid_general hu hv h h'
      exact ⟨⟨b1, b2⟩, b3⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := B
  obtain ⟨s1, s2⟩ := stack_cupCap hw hu h hwi
  -- the triple `u, v, u`
  obtain ⟨c1, c2⟩ := stack_assoc hu hv hu
  rw [b1, b2, b3] at c1
  rw [b2] at c2
  have x1 : (stack u (stack v u).1).2 = 0 := by omega
  have x2 : (stack u (stack v u).1).1 = u := c2.symm
  -- the triple `w, u, v u`
  obtain ⟨d1, d2⟩ := stack_assoc hw hu (isPairing_stack hv hu)
  rw [s1, s2, x1, x2, s1] at d1
  rw [s2, x2, s2] at d2
  have y1 : (stack w (stack v u).1).2 = 0 := by omega
  -- the triple `w, v, u`
  obtain ⟨e1, e2⟩ := stack_assoc hw hv hu
  rw [b3, y1] at e1
  rw [d2] at e2
  exact ⟨by omega, Prod.ext e2 (by omega)⟩

end CatLib.TemperleyLieb

/-
Through strands and innermost arcs of Temperley–Lieb pairings.
-/

/-!
# Arcs that survive stacking, through strands and innermost arcs

Facts about the raw pairings of `CatLib.TemperleyLieb.Diagram` that control the number of through
strands:

* `stack_inl_of_inl`, `stack_inr_of_inr`: an arc between two bottom points of the lower strip,
  or two top points of the upper strip, is still there after stacking;
* `exists_inl_inl_of_lt`, `exists_inr_inr_of_lt`: a pairing between unequal numbers of points has
  an arc on the longer side;
* `IsDiagram.eq_idPartner`: a crossingless pairing of `t` bottom and `t` top points without an arc
  between bottom points is the identity;
* `IsDiagram.exists_inr_succ`, `IsDiagram.exists_inl_succ`: an arc between two top (bottom) points
  forces an arc between two neighbouring top (bottom) points.
-/

namespace CatLib.TemperleyLieb

section fold

variable {W : Type*} [DecidableEq W]

/-- An arc between two points that are not joined survives a run of splices. -/
theorem foldl_joinStep_apply_of_not_mem (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (w w' : W), σ w = w' → w ∉ pairPoints L → w' ∉ pairPoints L →
      (L.foldl joinStep (σ, n)).1 w = w' := by
  induction L with
  | nil => intro σ n w w' h _ _; exact h
  | cons y L ih =>
    intro σ n w w' h hw hw'
    have h1 : w ≠ y.1 ∧ w ≠ y.2 ∧ w ∉ pairPoints L := by
      refine ⟨fun e => hw ⟨y, List.mem_cons_self, Or.inl e⟩,
        fun e => hw ⟨y, List.mem_cons_self, Or.inr e⟩, ?_⟩
      rintro ⟨z, hz, hz'⟩
      exact hw ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    have h2 : w' ≠ y.1 ∧ w' ≠ y.2 ∧ w' ∉ pairPoints L := by
      refine ⟨fun e => hw' ⟨y, List.mem_cons_self, Or.inl e⟩,
        fun e => hw' ⟨y, List.mem_cons_self, Or.inr e⟩, ?_⟩
      rintro ⟨z, hz, hz'⟩
      exact hw' ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    rw [List.foldl_cons]
    apply ih _ _ w w' _ h1.2.2 h2.2.2
    change splice σ y.1 y.2 w = w'
    rw [splice_of_ne h1.1 h1.2.1 (h ▸ h2.1) (h ▸ h2.2.1), h]

end fold

variable {l m p : ℕ}

/-- The points joined when two strips are stacked are the top points of the lower strip and the
bottom points of the upper one. -/
theorem mem_pairPoints_stack_iff (w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :
    w ∈ pairPoints ((List.finRange m).map fun j =>
      ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j))) ↔
      (∃ j, w = Sum.inl (Sum.inr j)) ∨ ∃ j, w = Sum.inr (Sum.inl j) := by
  simp only [pairPoints, List.mem_map, List.mem_finRange, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨j, rfl⟩, h | h⟩
    · exact Or.inl ⟨j, h⟩
    · exact Or.inr ⟨j, h⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, ⟨j, rfl⟩, Or.inl rfl⟩
    · exact ⟨_, ⟨j, rfl⟩, Or.inr rfl⟩

/-- An arc between two bottom points of the lower strip survives stacking. -/
theorem stack_inl_of_inl (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    {a a' : Fin l} (h : σ (Sum.inl a) = Sum.inl a') : (stack σ τ).1 (Sum.inl a) = Sum.inl a' := by
  have key := foldl_joinStep_apply_of_not_mem
    ((List.finRange m).map fun j =>
      ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j)))
    (Sum.map σ τ) 0 (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl a')) (by simp [h])
    (by rw [mem_pairPoints_stack_iff]; simp) (by rw [mem_pairPoints_stack_iff]; simp)
  simp only [stack, Sum.map_inl]
  rw [key]
  rfl

/-- An arc between two top points of the upper strip survives stacking. -/
theorem stack_inr_of_inr (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    {c c' : Fin p} (h : τ (Sum.inr c) = Sum.inr c') : (stack σ τ).1 (Sum.inr c) = Sum.inr c' := by
  have key := foldl_joinStep_apply_of_not_mem
    ((List.finRange m).map fun j =>
      ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j)))
    (Sum.map σ τ) 0 (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inr c')) (by simp [h])
    (by rw [mem_pairPoints_stack_iff]; simp) (by rw [mem_pairPoints_stack_iff]; simp)
  simp only [stack, Sum.map_inr]
  rw [key]
  rfl

/-! ### Counting through strands -/

/-- With more bottom points than top points, some arc joins two bottom points. -/
theorem exists_inl_inl_of_lt {t j : ℕ} {f : Fin t ⊕ Fin j → Fin t ⊕ Fin j}
    (hf : ∀ x, f (f x) = x) (h : j < t) : ∃ a a', f (Sum.inl a) = Sum.inl a' := by
  by_contra hcon
  have h1 : ∀ a : Fin t, ∃ b : Fin j, f (Sum.inl a) = Sum.inr b := by
    intro a
    rcases hfa : f (Sum.inl a) with a' | b
    · exact (hcon ⟨a, a', hfa⟩).elim
    · exact ⟨b, rfl⟩
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro a a' e
    have : f (Sum.inl a) = f (Sum.inl a') := by rw [hg, hg, e]
    have := congrArg f this
    rw [hf, hf] at this
    exact Sum.inl_injective this
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at this
  exact h.not_ge this

/-- With more top points than bottom points, some arc joins two top points. -/
theorem exists_inr_inr_of_lt {t j : ℕ} {f : Fin t ⊕ Fin j → Fin t ⊕ Fin j}
    (hf : ∀ x, f (f x) = x) (h : t < j) : ∃ b b', f (Sum.inr b) = Sum.inr b' := by
  by_contra hcon
  have h1 : ∀ b : Fin j, ∃ a : Fin t, f (Sum.inr b) = Sum.inl a := by
    intro b
    rcases hfb : f (Sum.inr b) with a | b'
    · exact ⟨a, rfl⟩
    · exact (hcon ⟨b, b', hfb⟩).elim
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro b b' e
    have : f (Sum.inr b) = f (Sum.inr b') := by rw [hg, hg, e]
    have := congrArg f this
    rw [hf, hf] at this
    exact Sum.inr_injective this
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at this
  exact h.not_ge this

/-- A crossingless pairing on `t` bottom and `t` top points in which no arc joins two bottom
points is the identity pairing. -/
theorem IsDiagram.eq_idPartner {t : ℕ} {f : Fin t ⊕ Fin t → Fin t ⊕ Fin t} (hf : IsDiagram f)
    (h : ∀ a a', f (Sum.inl a) ≠ Sum.inl a') : f = idPartner t := by
  obtain ⟨f1, f2, f3⟩ := hf
  have h1 : ∀ a : Fin t, ∃ b : Fin t, f (Sum.inl a) = Sum.inr b := by
    intro a
    rcases hfa : f (Sum.inl a) with a' | b
    · exact (h a a' hfa).elim
    · exact ⟨b, rfl⟩
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro a a' e
    have : f (Sum.inl a) = f (Sum.inl a') := by rw [hg, hg, e]
    have := congrArg f this
    rw [f1, f1] at this
    exact Sum.inl_injective this
  have hmono : StrictMono g := by
    intro a a' haa'
    by_contra hcon
    have hne : g a ≠ g a' := fun e => (ne_of_lt haa') (hinj e)
    have hlt : g a' < g a := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm hne)
    apply f3 (Sum.inl a) (Sum.inl a')
    · simpa [boundaryPos] using haa'
    · rw [hg]
      simp only [boundaryPos]
      exact Nat.lt_add_right _ a'.2
    · rw [hg, hg]
      simp only [boundaryPos]
      have := Fin.lt_def.mp hlt
      omega
  have hid : ∀ a, g a = a := fun a =>
    le_antisymm (StrictMono.apply_le hmono) (StrictMono.le_apply hmono)
  funext x
  rcases x with a | b
  · rw [hg, hid]; rfl
  · have := hg b
    rw [hid] at this
    have := congrArg f this
    rw [f1] at this
    rw [← this]; rfl

/-! ### Innermost arcs -/

/-- If some arc of a crossingless pairing joins two top points, then some arc joins two
neighbouring top points. -/
theorem IsDiagram.exists_inr_succ {m n : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    {b b' : Fin n} (h : f (Sum.inr b) = Sum.inr b') :
    ∃ (i : ℕ) (hi : i + 1 < n), f (Sum.inr ⟨i, by omega⟩) = Sum.inr ⟨i + 1, hi⟩ := by
  obtain ⟨f1, f2, f3⟩ := hf
  -- strong induction on the distance between the two ends
  suffices H : ∀ (d : ℕ) (b b' : Fin n), (b : ℕ) < b' → (b' : ℕ) - b ≤ d →
      f (Sum.inr b) = Sum.inr b' →
      ∃ (i : ℕ) (hi : i + 1 < n), f (Sum.inr ⟨i, Nat.lt_of_succ_le hi.le⟩) = Sum.inr ⟨i + 1, hi⟩ by
    rcases lt_trichotomy (b : ℕ) b' with hlt | heq | hgt
    · exact H _ b b' hlt le_rfl h
    · exact (f2 (Sum.inr b) (by rw [h, Fin.ext heq])).elim
    · refine H _ b' b hgt le_rfl ?_
      rw [← h, f1]
  intro d
  induction d with
  | zero => intro b b' hlt hd _; omega
  | succ d ih =>
    intro b b' hlt hd hb
    by_cases hadj : (b : ℕ) + 1 = b'
    · refine ⟨b, hadj.trans_lt b'.2, ?_⟩
      have e1 : (⟨(b : ℕ), b.2⟩ : Fin n) = b := Fin.ext rfl
      have e2 : (⟨(b : ℕ) + 1, hadj.trans_lt b'.2⟩ : Fin n) = b' := Fin.ext hadj
      rw [e1, e2, hb]
    · -- a point strictly between
      have hc : (b : ℕ) + 1 < n := (Nat.succ_le_of_lt hlt).trans_lt b'.2
      set c : Fin n := ⟨(b : ℕ) + 1, hc⟩ with hcdef
      have hbb' : f (Sum.inr b') = Sum.inr b := by rw [← hb, f1]
      rcases hfc : f (Sum.inr c) with a | c'
      · -- partner at the bottom: crossing
        exfalso
        apply f3 (Sum.inl a) (Sum.inr b')
        · simp only [boundaryPos]; exact Nat.lt_add_right _ a.2
        · have : f (Sum.inl a) = Sum.inr c := by rw [← hfc, f1]
          rw [this]
          simp only [boundaryPos, hcdef]
          omega
        · have : f (Sum.inl a) = Sum.inr c := by rw [← hfc, f1]
          rw [this, hbb']
          simp only [boundaryPos, hcdef]
          omega
      · have hcc' : (c' : ℕ) ≠ c := by
          intro e
          exact f2 (Sum.inr c) (by rw [hfc, Fin.ext e])
        have hc'b : (c' : ℕ) ≠ b := by
          intro e
          have : f (Sum.inr c) = Sum.inr b := by rw [hfc, Fin.ext e]
          have := congrArg f this
          rw [f1, hb] at this
          have := congrArg Fin.val (Sum.inr_injective this)
          simp only [hcdef] at this
          omega
        have hc'b' : (c' : ℕ) ≠ b' := by
          intro e
          have : f (Sum.inr c) = Sum.inr b' := by rw [hfc, Fin.ext e]
          have := congrArg f this
          rw [f1, hbb'] at this
          have := congrArg Fin.val (Sum.inr_injective this)
          simp only [hcdef] at this
          omega
        have hcval : (c : ℕ) = b + 1 := rfl
        -- `c'` lies strictly between `b` and `b'`
        have hlow : (b : ℕ) < c' := by
          by_contra hcon
          apply f3 (Sum.inr b') (Sum.inr c)
          · simp only [boundaryPos]; omega
          · rw [hbb']; simp only [boundaryPos]; omega
          · rw [hbb', hfc]; simp only [boundaryPos]; omega
        have hhigh : (c' : ℕ) < b' := by
          by_contra hcon
          apply f3 (Sum.inr c') (Sum.inr b')
          · simp only [boundaryPos]; omega
          · have : f (Sum.inr c') = Sum.inr c := by rw [← hfc, f1]
            rw [this]; simp only [boundaryPos]; omega
          · have : f (Sum.inr c') = Sum.inr c := by rw [← hfc, f1]
            rw [this, hbb']; simp only [boundaryPos]; omega
        exact ih c c' (lt_of_le_of_ne (Nat.succ_le_of_lt hlow) hcc'.symm) (by omega) hfc

/-- If some arc of a crossingless pairing joins two bottom points, then some arc joins two
neighbouring bottom points. -/
theorem IsDiagram.exists_inl_succ {m n : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    {a a' : Fin m} (h : f (Sum.inl a) = Sum.inl a') :
    ∃ (i : ℕ) (hi : i + 1 < m), f (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, hi⟩ := by
  have h' : CatLib.TemperleyLieb.flipPartner f (Sum.inr a) = Sum.inr a' := by
    simp [CatLib.TemperleyLieb.flipPartner, h]
  obtain ⟨i, hi, hfi⟩ := hf.flipPartner.exists_inr_succ h'
  refine ⟨i, hi, ?_⟩
  have := congrArg Sum.swap hfi
  simpa [CatLib.TemperleyLieb.flipPartner] using this

end CatLib.TemperleyLieb
