/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/Semantics, Lemmas/TemperleyLieb/StackMatrix, Lemmas/TemperleyLieb/StackLaws.
-/
module

public import CatLib.TemperleyLieb.Diagram
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-
Colouring semantics of stacking: a colouring of the boundary points is compatible with a pairing
when paired points have one colour. Stacking two pairings multiplies the 0/1 matrices that
record the compatible colourings, up to the factor (number of colours) ^ (closed loops).
-/

namespace CatLib.TemperleyLieb

variable {W : Type*} {C : Type*}

/-- A colouring is compatible with a pairing when the two ends of every arc have one colour. -/
def Compat (σ : W → W) (c : W → C) : Prop :=
  ∀ w, c (σ w) = c w

open Classical in
/-- The weight of a colouring: `1` if it is compatible with the pairing, else `0`. -/
noncomputable def wt (σ : W → W) (c : W → C) : ℕ :=
  if Compat σ c then 1 else 0

/-- Colour the two points `y`, `y'` with `a`: the result is compatible with `σ` exactly when the
colouring is compatible with the spliced pairing and, unless `y`, `y'` are the two ends of one
arc, `a` is the colour of the partner of `y`. -/
theorem compat_update_iff [DecidableEq W] {σ : W → W} {D : Set W} (h : IsPairing σ D) {y y' : W}
    (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y') (c : W → C) (a : C) :
    Compat σ (Function.update (Function.update c y a) y' a) ↔
      Compat (splice σ y y') c ∧ (σ y ≠ y' → a = c (σ y)) := by
  obtain ⟨hinv, hfix⟩ := h
  unfold Compat splice
  simp only [Function.update_apply]
  constructor
  · intro H
    refine ⟨fun w => ?_, fun hn => ?_⟩
    · have := H w
      have := H y
      have := H y'
      grind
    · have := H y
      grind
  · rintro ⟨H, H'⟩ w
    have := H w
    have := H (σ y)
    have := H (σ y')
    grind

/-- Summing the weight over the colour given to two joined points: the weight of the spliced
pairing, times the number of colours if the two points were the ends of one arc. -/
theorem sum_wt_update [DecidableEq W] [Fintype C] {σ : W → W} {D : Set W} (h : IsPairing σ D)
    {y y' : W} (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y') (c : W → C) :
    ∑ a : C, wt σ (Function.update (Function.update c y a) y' a) =
      (if σ y = y' then Fintype.card C else 1) * wt (splice σ y y') c := by
  classical
  simp only [wt, compat_update_iff h hy hy' hne]
  by_cases hl : σ y = y'
  · simp [hl]
  · simp only [hl, ne_eq, not_false_eq_true, forall_const, ite_false, one_mul]
    by_cases hc : Compat (splice σ y y') c
    · simp [hc]
    · simp [hc]

/-- The sum of `f` over all ways to give one colour to the two points of each listed pair. -/
def sumOver [DecidableEq W] [Fintype C] : List (W × W) → ((W → C) → ℕ) → (W → C) → ℕ
  | [], f, c => f c
  | y :: L, f, c =>
    sumOver L (fun c' => ∑ a : C, f (Function.update (Function.update c' y.1 a) y.2 a)) c

/-- `sumOver` is linear in the summand. -/
theorem sumOver_mul_left [DecidableEq W] [Fintype C] (L : List (W × W)) :
    ∀ (k : ℕ) (f : (W → C) → ℕ) (c : W → C),
      sumOver L (fun c' => k * f c') c = k * sumOver L f c := by
  induction L with
  | nil => intro k f c; rfl
  | cons y L ih =>
    intro k f c
    simp only [sumOver, ← Finset.mul_sum]
    exact ih k _ c

/-- Joining a list of pairs, summed over the colours of the joined points: the weight of the
resulting pairing times (number of colours) ^ (loops closed on the way). -/
theorem sumOver_wt [DecidableEq W] [Fintype C] (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L → ∀ c : W → C,
      Fintype.card C ^ n * sumOver L (wt σ) c =
        Fintype.card C ^ (L.foldl joinStep (σ, n)).2 * wt (L.foldl joinStep (σ, n)).1 c := by
  induction L with
  | nil => intro σ n D _ _ c; rfl
  | cons y L ih =>
    intro σ n D h hj c
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have hloc : (fun c' : W → C =>
        ∑ a : C, wt σ (Function.update (Function.update c' y.1 a) y.2 a)) =
        fun c' => (if σ y.1 = y.2 then Fintype.card C else 1) * wt (splice σ y.1 y.2) c' :=
      funext fun c' => sum_wt_update h h1 h2 h3 c'
    have key := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _
      (isPairing_splice h h1 h2 h3) h4 c
    have e : List.foldl joinStep (σ, n) (y :: L) =
        List.foldl joinStep (splice σ y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L := rfl
    rw [e, ← key]
    simp only [sumOver]
    rw [hloc, sumOver_mul_left]
    by_cases hl : σ y.1 = y.2
    · simp only [hl, ite_true, pow_succ]; ring
    · simp only [hl, ite_false, one_mul]

/-- Give the colour `β j` to the two points of the `j`-th pair, for every `j`. -/
def paint [DecidableEq W] : (m : ℕ) → (Fin m → W × W) → (Fin m → C) → (W → C) → W → C
  | 0, _, _, c => c
  | m + 1, g, β, c =>
    Function.update (Function.update (paint m (fun j => g j.succ) (fun j => β j.succ) c)
      (g 0).1 (β 0)) (g 0).2 (β 0)

/-- `sumOver` along a family of pairs indexed by `Fin m` is a sum over colourings of `Fin m`. -/
theorem sumOver_map_finRange [DecidableEq W] [Fintype C] :
    ∀ (m : ℕ) (g : Fin m → W × W) (f : (W → C) → ℕ) (c : W → C),
      sumOver ((List.finRange m).map g) f c = ∑ β : Fin m → C, f (paint m g β c) := by
  intro m
  induction m with
  | zero =>
    intro g f c
    simp [sumOver, paint]
  | succ m ih =>
    intro g f c
    rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [sumOver]
    have := ih (fun j => g j.succ)
      (fun c' => ∑ a : C, f (Function.update (Function.update c' (g 0).1 a) (g 0).2 a)) c
    rw [show (g ∘ Fin.succ) = fun j => g j.succ from rfl, this]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => C)
      (fun p : C × (Fin m → C) => f (paint (m + 1) g (Fin.cons p.1 p.2) c))
      (fun β => f (paint (m + 1) g β c)) (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
    simp [paint]

/-- Painting does not touch the points outside the pairs. -/
theorem paint_of_not_mem [DecidableEq W] :
    ∀ (m : ℕ) (g : Fin m → W × W) (β : Fin m → C) (c : W → C) (w : W),
      (∀ j, w ≠ (g j).1 ∧ w ≠ (g j).2) → paint m g β c w = c w := by
  intro m
  induction m with
  | zero => intro g β c w _; rfl
  | succ m ih =>
    intro g β c w hw
    simp only [paint]
    rw [Function.update_of_ne (hw 0).2, Function.update_of_ne (hw 0).1]
    exact ih _ _ c w fun j => hw j.succ

/-- Painting gives the `j`-th colour to both points of the `j`-th pair, when all the points
are distinct. -/
theorem paint_of_mem [DecidableEq W] :
    ∀ (m : ℕ) (g : Fin m → W × W) (β : Fin m → C) (c : W → C),
      (∀ i j, (g i).1 ≠ (g j).2) → (∀ i j, (g i).1 = (g j).1 → i = j) →
      (∀ i j, (g i).2 = (g j).2 → i = j) →
      ∀ j, paint m g β c (g j).1 = β j ∧ paint m g β c (g j).2 = β j := by
  intro m
  induction m with
  | zero => intro g β c _ _ _ j; exact j.elim0
  | succ m ih =>
    intro g β c h12 h1 h2 j
    simp only [paint]
    refine Fin.cases ?_ (fun j => ?_) j
    · constructor
      · rw [Function.update_of_ne (h12 0 0), Function.update_self]
      · rw [Function.update_self]
    · have hj := ih (fun j => g j.succ) (fun j => β j.succ) c (fun i j => h12 i.succ j.succ)
        (fun i j e => Fin.succ_injective _ (h1 _ _ e)) (fun i j e => Fin.succ_injective _
            (h2 _ _ e)) j
      constructor
      · rw [Function.update_of_ne (h12 j.succ 0), Function.update_of_ne
          (fun e => Fin.succ_ne_zero j (h1 _ _ e))]
        exact hj.1
      · rw [Function.update_of_ne (fun e => Fin.succ_ne_zero j (h2 _ _ e)),
          Function.update_of_ne (fun e => h12 0 j.succ e.symm)]
        exact hj.2

end CatLib.TemperleyLieb

/-
The compatible-colouring matrix of a pairing, and the product formula for stacking:
`colMatrix C σ * colMatrix C τ = (number of colours) ^ loops • colMatrix C (stack σ τ).1`.
-/

namespace CatLib.TemperleyLieb

open Sum

variable {C : Type*}

/-- The 0/1 matrix of a pairing `f` of `m` bottom and `n` top points: the entry at a colouring
of the bottom points and a colouring of the top points is `1` when together they are compatible
with `f`. -/
noncomputable def colMatrix (C : Type*) {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    Matrix (Fin m → C) (Fin n → C) ℕ :=
  fun c c' => wt f (Sum.elim c c')

/-- A colouring of two strips is compatible with the two pairings side by side exactly when
each part is compatible with its pairing. -/
theorem compat_sumMap {X Y : Type*} (σ : X → X) (τ : Y → Y) (c : X → C) (c' : Y → C) :
    Compat (Sum.map σ τ) (Sum.elim c c') ↔ Compat σ c ∧ Compat τ c' := by
  unfold Compat
  constructor
  · intro h
    exact ⟨fun x => h (inl x), fun y => h (inr y)⟩
  · rintro ⟨h1, h2⟩ (x | y)
    · exact h1 x
    · exact h2 y

/-- The weight of two pairings side by side is the product of the weights. -/
theorem wt_sumMap {X Y : Type*} (σ : X → X) (τ : Y → Y) (c : X → C) (c' : Y → C) :
    wt (Sum.map σ τ) (Sum.elim c c') = wt σ c * wt τ c' := by
  classical
  unfold wt
  rw [show Compat (Sum.map σ τ) (Sum.elim c c') = (Compat σ c ∧ Compat τ c') from
    propext (compat_sumMap σ τ c c')]
  by_cases h1 : Compat σ c <;> by_cases h2 : Compat τ c' <;> simp [h1, h2]

/-- Two pairings side by side form a pairing. -/
theorem isPairing_sumMap {X Y : Type*} {σ : X → X} {τ : Y → Y} (hσ : IsPairing σ ∅)
    (hτ : IsPairing τ ∅) : IsPairing (Sum.map σ τ) ∅ := by
  refine ⟨?_, ?_⟩
  · rintro (x | y)
    · simp [hσ.1 x]
    · simp [hτ.1 y]
  · rintro (x | y)
    · simpa using (hσ.2 x)
    · simpa using (hτ.2 y)

/-- A family of pairs of distinct points, none of them retired, can be joined in turn. -/
theorem joinable_map_finRange {W : Type*} :
    ∀ (m : ℕ) (g : Fin m → W × W) (D : Set W), (∀ j, (g j).1 ∉ D ∧ (g j).2 ∉ D) →
      (∀ i j, (g i).1 ≠ (g j).2) → (∀ i j, (g i).1 = (g j).1 → i = j) →
      (∀ i j, (g i).2 = (g j).2 → i = j) → Joinable D ((List.finRange m).map g) := by
  intro m
  induction m with
  | zero => intro g D _ _ _ _; simp [Joinable]
  | succ m ih =>
    intro g D hD h12 h1 h2
    rw [List.finRange_succ, List.map_cons, List.map_map]
    refine ⟨(hD 0).1, (hD 0).2, h12 0 0, ?_⟩
    refine ih (fun j => g j.succ) _ (fun j => ⟨?_, ?_⟩) (fun i j => h12 i.succ j.succ)
      (fun i j e => Fin.succ_injective _ (h1 _ _ e)) (fun i j e => Fin.succ_injective _ (h2 _ _ e))
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => Fin.succ_ne_zero j (h1 _ _ e), h12 j.succ 0, (hD j.succ).1⟩
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => h12 0 j.succ e.symm, fun e => Fin.succ_ne_zero j (h2 _ _ e), (hD j.succ).2⟩

/-- The points of a family of pairs indexed by `Fin m`. -/
theorem mem_pairPoints_map_finRange {W : Type*} (m : ℕ) (g : Fin m → W × W) (w : W) :
    w ∈ pairPoints ((List.finRange m).map g) ↔ ∃ j, w = (g j).1 ∨ w = (g j).2 := by
  simp [pairPoints]

section stack

variable {l m p : ℕ}

/-- The middle pairs of two stacked strips. -/
def midPair (l m p : ℕ) (j : Fin m) :
    ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :=
  (inl (inr j), inr (inl j))

/-- The pairing of all points of two stacked strips after the middle points have been joined. -/
def stackAll (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) → ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) × ℕ :=
  ((List.finRange m).map (midPair l m p)).foldl joinStep (Sum.map σ τ, 0)

/-- `stack` in terms of `stackAll`: the pairing. -/
theorem stack_fst (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    (x : Fin l ⊕ Fin p) : (stack σ τ).1 x =
      Sum.elim (Sum.elim inl fun _ => x) (Sum.elim (fun _ => x) inr)
        ((stackAll σ τ).1 (Sum.map inl inr x)) :=
  rfl

/-- `stack` in terms of `stackAll`: the number of loops. -/
theorem stack_snd (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (stack σ τ).2 = (stackAll σ τ).2 :=
  rfl

/-- After all middle points are joined, the pairing of the stacked strips is an involution whose
fixed points are exactly the middle points. -/
theorem isPairing_stackAll {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) :
    IsPairing (stackAll σ τ).1 {w | ∃ j : Fin m, w = inl (inr j) ∨ w = inr (inl j)} := by
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have := isPairing_foldl_joinStep _ _ 0 _ (isPairing_sumMap hσ hτ) hj
  have e : (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) ∪
      pairPoints ((List.finRange m).map (midPair l m p)) =
      {w | ∃ j : Fin m, w = inl (inr j) ∨ w = inr (inl j)} := by
    ext w
    rw [Set.empty_union, mem_pairPoints_map_finRange]
    rfl
  rw [e] at this
  exact this

/-- The pairing induced by stacking is a pairing of the outer points, and it is the restriction
of the pairing of all points. -/
theorem stackAll_outer {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (x : Fin l ⊕ Fin p) :
    (stackAll σ τ).1 (Sum.map inl inr x) = Sum.map inl inr ((stack σ τ).1 x) := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  rw [stack_fst]
  generalize hw : (stackAll σ τ).1 (Sum.map inl inr x) = w
  have hx : (stackAll σ τ).1 w = Sum.map inl inr x := by rw [← hw, hinv]
  rcases w with (a | j) | (j | c)
  · rfl
  · exfalso
    have h1 : (stackAll σ τ).1 (inl (inr j)) = inl (inr j) := (hfix _).2 ⟨j, Or.inl rfl⟩
    rw [h1] at hx
    rcases x with x | x <;> simp at hx
  · exfalso
    have h1 : (stackAll σ τ).1 (inr (inl j)) = inr (inl j) := (hfix _).2 ⟨j, Or.inr rfl⟩
    rw [h1] at hx
    rcases x with x | x <;> simp at hx
  · rfl

/-- Stacking two pairings without fixed points gives a pairing without fixed points. -/
theorem isPairing_stack {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) : IsPairing (stack σ τ).1 ∅ := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  have inj : Function.Injective (Sum.map (inl : Fin l → Fin l ⊕ Fin m) (inr : Fin p →
      Fin m ⊕ Fin p)) :=
    Sum.map_injective.2 ⟨inl_injective, inr_injective⟩
  refine ⟨fun x => inj ?_, fun x => ?_⟩
  · rw [← stackAll_outer hσ hτ, ← stackAll_outer hσ hτ, hinv]
  · simp only [Set.mem_empty_iff_false, iff_false]
    intro e
    have h1 : (stackAll σ τ).1 (Sum.map inl inr x) = Sum.map inl inr x := by
      rw [stackAll_outer hσ hτ, e]
    obtain ⟨j, hj⟩ := (hfix _).1 h1
    rcases x with x | x <;> simp at hj

variable [Fintype C] [Nonempty C]

/-- Stacking multiplies the colouring matrices, up to the factor
(number of colours) ^ (number of closed loops). -/
theorem colMatrix_mul {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) :
    colMatrix C σ * colMatrix C τ = Fintype.card C ^ (stack σ τ).2 • colMatrix C (stack σ τ).1 := by
  classical
  ext cA cC
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  let d : Fin m → C := fun _ => Classical.arbitrary C
  let c0 : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → C := Sum.elim (Sum.elim cA d) (Sum.elim d cC)
  have hpaint : ∀ β : Fin m → C,
      paint m (midPair l m p) β c0 = Sum.elim (Sum.elim cA β) (Sum.elim β cC) := by
    intro β
    have hm := paint_of_mem m (midPair l m p) β c0 (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
    funext w
    rcases w with (a | j) | (j | c)
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
    · exact (hm j).1
    · exact (hm j).2
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have key := sumOver_wt ((List.finRange m).map (midPair l m p)) (Sum.map σ τ) 0 ∅
    (isPairing_sumMap hσ hτ) hj c0
  rw [sumOver_map_finRange] at key
  simp only [pow_zero, one_mul, hpaint, wt_sumMap] at key
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [colMatrix]
  rw [key, stack_snd]
  simp only [stackAll, smul_eq_mul]
  congr 1
  -- the weight of the full pairing is the weight of its restriction to the outer points
  unfold wt
  have hiff : Compat (stackAll σ τ).1 c0 ↔ Compat (stack σ τ).1 (Sum.elim cA cC) := by
    unfold Compat
    constructor
    · intro H x
      have h1 := H (Sum.map inl inr x)
      rw [stackAll_outer hσ hτ] at h1
      rcases x with x | x <;> rcases hx : (stack σ τ).1 _ with y | y <;> simp_all [c0]
    · intro H w
      rcases w with (a | j) | (j | c)
      · have h1 := H (inl a)
        have h2 := stackAll_outer hσ hτ (inl a)
        simp only [Sum.map_inl] at h2
        rw [h2]
        rcases hx : (stack σ τ).1 (inl a) with y | y <;> simp_all [c0]
      · rw [(hfix _).2 ⟨j, Or.inl rfl⟩]
      · rw [(hfix _).2 ⟨j, Or.inr rfl⟩]
      · have h1 := H (inr c)
        have h2 := stackAll_outer hσ hτ (inr c)
        simp only [Sum.map_inr] at h2
        rw [h2]
        rcases hx : (stack σ τ).1 (inr c) with y | y <;> simp_all [c0]
  simp only [stackAll] at hiff
  rw [show Compat (List.foldl joinStep (Sum.map σ τ, 0)
      (List.map (midPair l m p) (List.finRange m))).1 c0 =
      Compat (stack σ τ).1 (Sum.elim cA cC) from propext hiff]

end stack

end CatLib.TemperleyLieb

/-
Laws of stacking, derived from the colouring matrices: associativity with the loop count,
the identity pairing as a two-sided unit, and compatibility with reflection.
-/

namespace CatLib.TemperleyLieb

open Sum

/-- The colouring matrix at two constant colourings of one colour is `1`. -/
theorem colMatrix_const {C : Type*} {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (a : C) :
    colMatrix C f (fun _ => a) (fun _ => a) = 1 := by
  classical
  unfold colMatrix wt
  rw [ite_eq_left]
  intro w
  rcases w with w | w <;> rcases f _ with v | v <;> rfl

/-- A pairing without fixed points is determined by its colouring matrix with two colours. -/
theorem colMatrix_injective {m n : ℕ} {f g : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅)
    (hg : IsPairing g ∅) (h : colMatrix Bool f = colMatrix Bool g) : f = g := by
  classical
  funext x
  let c : Fin m ⊕ Fin n → Bool := fun w => decide (w = x ∨ w = f x)
  have hc : Compat f c := by
    intro w
    simp only [c, decide_eq_decide]
    constructor
    · rintro (e | e)
      · right; rw [← e, hf.1]
      · left; rw [← hf.1 w, e, hf.1]
    · rintro (e | e)
      · right; rw [e]
      · left; rw [e, hf.1]
  have h1 : colMatrix Bool f (c ∘ inl) (c ∘ inr) = 1 := by
    unfold colMatrix wt
    rw [Sum.elim_comp_inl_inr, ite_eq_left hc]
  rw [h] at h1
  have hc' : Compat g c := by
    unfold colMatrix wt at h1
    rw [Sum.elim_comp_inl_inr] at h1
    by_contra hn
    rw [ite_eq_right hn] at h1
    exact absurd h1 (by decide)
  have h2 := hc' x
  simp only [c, decide_eq_decide, true_or, iff_true] at h2
  rcases h2 with e | e
  · exact absurd ((hg.2 x).1 e) (Set.notMem_empty x)
  · exact e.symm

/-- Two multiples of 0/1 colouring matrices by powers of two agree only if the powers and the
pairings agree. -/
theorem eq_of_pow_smul_colMatrix_eq {m n : ℕ} {f g : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : IsPairing f ∅) (hg : IsPairing g ∅) {i j : ℕ}
    (h : (2 : ℕ) ^ i • colMatrix Bool f = 2 ^ j • colMatrix Bool g) : i = j ∧ f = g := by
  have h1 := congrFun (congrFun h (fun _ => true)) (fun _ => true)
  simp only [Matrix.smul_apply, colMatrix_const, smul_eq_mul, mul_one] at h1
  have hij : i = j := Nat.pow_right_injective (le_refl 2) h1
  refine ⟨hij, colMatrix_injective hf hg ?_⟩
  subst hij
  ext c c'
  have h2 := congrFun (congrFun h c) c'
  simp only [Matrix.smul_apply, smul_eq_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h2

section laws

variable {l m p q : ℕ}

/-- Stacking is associative, and the loop counts of the two ways of stacking three pairings
agree. -/
theorem stack_assoc {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    {c : Fin p ⊕ Fin q → Fin p ⊕ Fin q} (ha : IsPairing a ∅) (hb : IsPairing b ∅)
    (hc : IsPairing c ∅) :
    (stack a b).2 + (stack (stack a b).1 c).2 = (stack b c).2 + (stack a (stack b c).1).2 ∧
      (stack (stack a b).1 c).1 = (stack a (stack b c).1).1 := by
  have hab := isPairing_stack ha hb
  have hbc := isPairing_stack hb hc
  have e1 : colMatrix Bool a * colMatrix Bool b * colMatrix Bool c =
      2 ^ ((stack a b).2 + (stack (stack a b).1 c).2) •
        colMatrix Bool (stack (stack a b).1 c).1 := by
    rw [colMatrix_mul ha hb, Matrix.smul_mul, colMatrix_mul hab hc, smul_smul, ← pow_add,
      Fintype.card_bool]
  have e2 : colMatrix Bool a * (colMatrix Bool b * colMatrix Bool c) =
      2 ^ ((stack b c).2 + (stack a (stack b c).1).2) •
        colMatrix Bool (stack a (stack b c).1).1 := by
    rw [colMatrix_mul hb hc, Matrix.mul_smul, colMatrix_mul ha hbc, smul_smul, ← pow_add,
      Fintype.card_bool]
  rw [Matrix.mul_assoc, e2] at e1
  exact (eq_of_pow_smul_colMatrix_eq (isPairing_stack ha hbc) (isPairing_stack hab hc) e1).imp
    Eq.symm Eq.symm

/-- The identity pairing is a pairing without fixed points. -/
theorem isPairing_idPartner (n : ℕ) : IsPairing (idPartner n) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases w with w | w <;> rfl
  · rcases w with w | w <;> simp [idPartner]

/-- The colouring matrix of the identity pairing is the identity matrix. -/
theorem colMatrix_idPartner (C : Type*) [DecidableEq C] (n : ℕ) :
    colMatrix C (idPartner n) = 1 := by
  ext c c'
  unfold colMatrix wt
  rw [Matrix.one_apply]
  have : Compat (idPartner n) (Sum.elim c c') ↔ c = c' := by
    constructor
    · intro h
      funext i
      exact (h (inl i)).symm
    · rintro rfl w
      rcases w with w | w <;> rfl
  by_cases hc : c = c'
  · rw [ite_eq_left (this.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (this.1 h)), ite_eq_right hc]

/-- Stacking a pairing on the identity pairing changes nothing and closes no loop. -/
theorem stack_idPartner_left {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    (stack (idPartner l) a).2 = 0 ∧ (stack (idPartner l) a).1 = a := by
  have e := colMatrix_mul (C := Bool) (isPairing_idPartner l) ha
  rw [colMatrix_idPartner, Matrix.one_mul, Fintype.card_bool] at e
  have e' : (2 : ℕ) ^ 0 • colMatrix Bool a =
      2 ^ (stack (idPartner l) a).2 • colMatrix Bool (stack (idPartner l) a).1 := by
    rw [pow_zero, one_smul]; exact e
  exact (eq_of_pow_smul_colMatrix_eq ha (isPairing_stack (isPairing_idPartner l) ha) e').imp
    Eq.symm Eq.symm

/-- Stacking the identity pairing on a pairing changes nothing and closes no loop. -/
theorem stack_idPartner_right {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    (stack a (idPartner m)).2 = 0 ∧ (stack a (idPartner m)).1 = a := by
  have e := colMatrix_mul (C := Bool) ha (isPairing_idPartner m)
  rw [colMatrix_idPartner, Matrix.mul_one, Fintype.card_bool] at e
  have e' : (2 : ℕ) ^ 0 • colMatrix Bool a =
      2 ^ (stack a (idPartner m)).2 • colMatrix Bool (stack a (idPartner m)).1 := by
    rw [pow_zero, one_smul]; exact e
  exact (eq_of_pow_smul_colMatrix_eq ha (isPairing_stack ha (isPairing_idPartner m)) e').imp
    Eq.symm Eq.symm

/-- The reflection of a pairing without fixed points is one. -/
theorem isPairing_flipPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    IsPairing (flipPartner a) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · simp [flipPartner, ha.1]
  · simp only [flipPartner, Set.mem_empty_iff_false, iff_false]
    intro e
    have : a w.swap = w.swap := by
      have := congrArg Sum.swap e
      simpa using this
    exact Set.notMem_empty _ ((ha.2 _).1 this)

/-- The colouring matrix of the reflected pairing is the transpose. -/
theorem colMatrix_flipPartner (C : Type*) (a : Fin l ⊕ Fin m → Fin l ⊕ Fin m) :
    colMatrix C (flipPartner a) = (colMatrix C a).transpose := by
  classical
  ext c c'
  rw [Matrix.transpose_apply]
  unfold colMatrix wt
  have hswap : (Sum.elim c c' : Fin m ⊕ Fin l → C) ∘ Sum.swap = Sum.elim c' c := by
    funext w
    rcases w with w | w <;> rfl
  have : Compat (flipPartner a) (Sum.elim c c') ↔ Compat a (Sum.elim c' c) := by
    rw [← hswap]
    unfold Compat flipPartner
    constructor
    · intro h w
      have := h w.swap
      simpa using this
    · intro h w
      have := h w.swap
      simpa using this
  rw [show Compat (flipPartner a) (Sum.elim c c') = Compat a (Sum.elim c' c) from propext this]

/-- Reflection reverses stacking and keeps the number of loops. -/
theorem stack_flipPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    (stack (flipPartner b) (flipPartner a)).2 = (stack a b).2 ∧
      (stack (flipPartner b) (flipPartner a)).1 = flipPartner (stack a b).1 := by
  have e := colMatrix_mul (C := Bool) (isPairing_flipPartner hb) (isPairing_flipPartner ha)
  rw [colMatrix_flipPartner, colMatrix_flipPartner, ← Matrix.transpose_mul, colMatrix_mul ha hb,
    Matrix.transpose_smul, ← colMatrix_flipPartner] at e
  exact (eq_of_pow_smul_colMatrix_eq (isPairing_flipPartner (isPairing_stack ha hb))
    (isPairing_stack (isPairing_flipPartner hb) (isPairing_flipPartner ha)) e).imp Eq.symm Eq.symm

end laws

end CatLib.TemperleyLieb
