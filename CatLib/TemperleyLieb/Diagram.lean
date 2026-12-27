/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TemperleyLieb/Diagram, Lemmas/TemperleyLieb/Pairing, Lemmas/TemperleyLieb/Ops.
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Range
public import Mathlib.Data.Set.Insert
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring

@[expose] public section

/-
Temperley–Lieb diagrams: crossingless pairings of points on the two sides of a strip,
and the raw operations on their pairing functions (stacking, identity, reflection, juxtaposition,
generators).
-/

namespace CatLib.TemperleyLieb

/-- Position of a boundary point of a strip with `m` bottom points (`Sum.inl`) and `n` top points
(`Sum.inr`), both numbered from the left: the boundary is read counterclockwise from the bottom
left corner, so the bottom points come first, from left to right, and then the top points, from
right to left. -/
def boundaryPos {m n : ℕ} : Fin m ⊕ Fin n → ℕ
  | Sum.inl i => i
  | Sum.inr j => m + (n - 1 - j)

/-- A function on the `m + n` boundary points is the pairing of a crossingless diagram when it
is an involution without fixed points and no two of its pairs interlace along the boundary. -/
def IsDiagram {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Prop :=
  (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
    ∀ x y, boundaryPos x < boundaryPos y → boundaryPos y < boundaryPos (f x) →
      boundaryPos (f x) < boundaryPos (f y) → False

instance IsDiagram.decidable {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    Decidable (IsDiagram f) := by
  unfold IsDiagram
  infer_instance

/-- A Temperley–Lieb `(m, n)`-diagram: `m` points on the bottom edge and `n` points on the top
edge of a strip, joined in pairs by arcs that do not cross. It is recorded by the function that
sends each boundary point to the other end of its arc.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: the source's `n`-diagrams are the case `m = n` with `n` positive; here the two edges may carry different numbers of points, also none. Bottom points are `Sum.inl i`, top points `Sum.inr j`, numbered from the left; the strip is horizontal, where Ridout and Saint-Aubin draw it vertical. -/
def Diagram (m n : ℕ) : Type :=
  {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n // IsDiagram f}

instance Diagram.decidableEq (m n : ℕ) : DecidableEq (Diagram m n) := by
  unfold Diagram
  infer_instance

instance Diagram.fintype (m n : ℕ) : Fintype (Diagram m n) := by
  unfold Diagram
  infer_instance

/-- Join two points `y`, `y'` of a pairing `σ`: both leave the pairing (they become fixed
points) and the points that were paired with them are paired with each other. If `y` and `y'`
were paired with each other, nothing else changes. -/
def splice {W : Type*} [DecidableEq W] (σ : W → W) (y y' : W) : W → W := fun w =>
  if w = y ∨ w = y' then w
  else if σ w = y then σ y'
  else if σ w = y' then σ y
  else σ w

/-- One step of stacking: join `y` and `y'`, and count a closed loop if they were the two ends
of one arc. -/
def joinStep {W : Type*} [DecidableEq W] (s : (W → W) × ℕ) (y : W × W) : (W → W) × ℕ :=
  (splice s.1 y.1 y.2, if s.1 y.1 = y.2 then s.2 + 1 else s.2)

/-- Stack the pairing `τ` of a strip on top of the pairing `σ` of another one: the `j`-th top
point of the lower strip is joined to the `j`-th bottom point of the upper strip, for
`j = 0, 1, …` in turn. The result is the pairing induced on the bottom points of the lower strip
and the top points of the upper strip, together with the number of closed loops that were
formed in the middle.

See more: khovanov-functor-valued-tangles p.11
Convention: `stack σ τ` puts `τ` above `σ`: it is Khovanov's `ba` for `a = σ`, `b = τ`, as the pair of `ba` with its circles removed and the number of circles. The maps need not be matchings: there, outside the sources' domain, a point whose strand ends at a middle point is sent to itself. -/
def stack {l m p : ℕ} (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (Fin l ⊕ Fin p → Fin l ⊕ Fin p) × ℕ :=
  let s := ((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl
    joinStep (Sum.map σ τ, 0)
  (fun x => Sum.elim (Sum.elim Sum.inl fun _ => x) (Sum.elim (fun _ => x) Sum.inr)
    (s.1 (Sum.map Sum.inl Sum.inr x)), s.2)

/-- The pairing of the identity diagram on `n` strands: the `i`-th bottom point is joined to the
`i`-th top point. -/
def idPartner (n : ℕ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
  Sum.swap

/-- The pairing of a diagram reflected in a horizontal line: bottom and top change places. -/
def flipPartner {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Fin n ⊕ Fin m → Fin n ⊕ Fin m :=
  fun x => Sum.swap (f (Sum.swap x))

/-- The boundary points of two strips placed side by side, the second to the right of the
first, as the boundary points of one strip. -/
def tensorEquiv (m n m' n' : ℕ) :
    (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n') ≃ Fin (m + m') ⊕ Fin (n + n') :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- The pairing of two diagrams placed side by side, `g` to the right of `f`. -/
def tensorPartner {m n m' n' : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') :
    Fin (m + m') ⊕ Fin (n + n') → Fin (m + m') ⊕ Fin (n + n') :=
  fun x => tensorEquiv m n m' n' (Sum.map f g ((tensorEquiv m n m' n').symm x))

/-- The pairing of the `i`-th generator on `n` strands, for `i + 1 < n`: the bottom points `i`
and `i + 1` are joined, the top points `i` and `i + 1` are joined, and every other bottom point
is joined to the top point above it. -/
def cupCapPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl j =>
    if (j : ℕ) = i then Sum.inl ⟨i + 1, h⟩
    else if (j : ℕ) = i + 1 then Sum.inl ⟨i, Nat.lt_of_succ_lt h⟩
    else Sum.inr j
  | Sum.inr j =>
    if (j : ℕ) = i then Sum.inr ⟨i + 1, h⟩
    else if (j : ℕ) = i + 1 then Sum.inr ⟨i, Nat.lt_of_succ_lt h⟩
    else Sum.inl j

end CatLib.TemperleyLieb

/-
Invariants of the stacking procedure of `CatLib.TemperleyLieb.Diagram`: a pairing with a set of
retired points, what one splice does to it, and what a whole run of splices does.
-/

namespace CatLib.TemperleyLieb

variable {W : Type*} [DecidableEq W]

/-- `σ` is a pairing of the points outside `D`: an involution whose fixed points are exactly
the points of `D`. -/
def IsPairing (σ : W → W) (D : Set W) : Prop :=
  (∀ w, σ (σ w) = w) ∧ ∀ w, σ w = w ↔ w ∈ D

/-- A splice fixes the first of the two points that it joins. -/
theorem splice_left (σ : W → W) (y y' : W) : splice σ y y' y = y := by
  simp [splice]

/-- A splice fixes the second of the two points that it joins. -/
theorem splice_right (σ : W → W) (y y' : W) : splice σ y y' y' = y' := by
  simp [splice]

/-- Away from the two joined points and their partners a splice changes nothing. -/
theorem splice_of_ne {σ : W → W} {y y' w : W} (h1 : w ≠ y) (h2 : w ≠ y') (h3 : σ w ≠ y)
    (h4 : σ w ≠ y') : splice σ y y' w = σ w := by
  simp [splice, h1, h2, h3, h4]

/-- One splice keeps a pairing a pairing, and retires the two joined points. -/
theorem isPairing_splice {σ : W → W} {D : Set W} (h : IsPairing σ D) {y y' : W} (hy : y ∉ D)
    (hy' : y' ∉ D) (hne : y ≠ y') : IsPairing (splice σ y y') (insert y (insert y' D)) := by
  obtain ⟨hinv, hfix⟩ := h
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold splice
    grind
  · unfold splice
    simp only [Set.mem_insert_iff]
    grind

/-- The points of a list of pairs. -/
def pairPoints (L : List (W × W)) : Set W :=
  {w | ∃ y ∈ L, w = y.1 ∨ w = y.2}

/-- A list of pairs of points may be joined in turn, starting from a pairing with retired set
`D`, when its points are distinct and none is retired. -/
def Joinable (D : Set W) : List (W × W) → Prop
  | [] => True
  | y :: L => y.1 ∉ D ∧ y.2 ∉ D ∧ y.1 ≠ y.2 ∧ Joinable (insert y.1 (insert y.2 D)) L

/-- The first component of one step of stacking. -/
theorem joinStep_fst (s : (W → W) × ℕ) (y : W × W) : (joinStep s y).1 = splice s.1 y.1 y.2 :=
  rfl

/-- The second component of one step of stacking. -/
theorem joinStep_snd (s : (W → W) × ℕ) (y : W × W) :
    (joinStep s y).2 = if s.1 y.1 = y.2 then s.2 + 1 else s.2 :=
  rfl

/-- Joining a list of pairs keeps a pairing a pairing and retires exactly their points. -/
theorem isPairing_foldl_joinStep (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L →
      IsPairing (L.foldl joinStep (σ, n)).1 (D ∪ pairPoints L) := by
  induction L with
  | nil =>
    intro σ n D h _
    have : D ∪ pairPoints ([] : List (W × W)) = D := by
      ext w; simp [pairPoints]
    rw [this]
    exact h
  | cons y L ih =>
    intro σ n D h hj
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _
      (isPairing_splice h h1 h2 h3) h4
    have e : D ∪ pairPoints (y :: L) = insert y.1 (insert y.2 D) ∪ pairPoints L := by
      ext w
      simp only [pairPoints, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
        exists_eq_or_imp]
      grind
    rw [e]
    exact this

end CatLib.TemperleyLieb

/-!
# Identity, reflection and juxtaposition of Temperley–Lieb pairings are crossingless

The raw pairing functions `idPartner`, `flipPartner f` and `tensorPartner f g` of
`CatLib.TemperleyLieb.Diagram` satisfy `IsDiagram` (for `f`, `g` that do). Also the behaviour of a
colouring that is constant on the arcs of these pairings, which gives the unit, reflection and
interchange laws of stacking through the colouring semantics.
-/

namespace CatLib.TemperleyLieb

/-- Boundary positions are smaller than the number of boundary points. -/
theorem boundaryPos_lt {m n : ℕ} (x : Fin m ⊕ Fin n) : boundaryPos x < m + n := by
  rcases x with i | j
  · simp only [boundaryPos]; exact Nat.lt_add_right _ i.2
  · simp only [boundaryPos]; omega

/-- The position of the `i`-th bottom point is `i`. -/
theorem boundaryPos_inl {m n : ℕ} (i : Fin m) : boundaryPos (Sum.inl i : Fin m ⊕ Fin n) = i := rfl

/-- The position of the `j`-th top point is `m + (n - 1 - j)`. -/
theorem boundaryPos_inr {m n : ℕ} (j : Fin n) :
    boundaryPos (Sum.inr j : Fin m ⊕ Fin n) = m + (n - 1 - j) := rfl

/-- Distinct boundary points have distinct positions. -/
theorem boundaryPos_injective {m n : ℕ} : Function.Injective (boundaryPos : Fin m ⊕ Fin n → ℕ) := by
  rintro (i | j) (i' | j') h <;> simp only [boundaryPos] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- The identity pairing is crossingless. -/
theorem isDiagram_idPartner (n : ℕ) : IsDiagram (idPartner n) := by
  refine ⟨fun x => by cases x <;> rfl, fun x => by cases x <;> simp [idPartner], ?_⟩
  rintro (i | i) (j | j) <;> simp only [idPartner, Sum.swap_inl, Sum.swap_inr,
      boundaryPos] <;> omega

/-- Exchanging bottom and top reverses the order of the boundary positions. -/
theorem boundaryPos_swap {m n : ℕ} (x : Fin m ⊕ Fin n) :
    boundaryPos x.swap + boundaryPos x + 1 = m + n := by
  rcases x with i | j <;> simp only [Sum.swap_inl, Sum.swap_inr, boundaryPos] <;> omega

/-- The reflection of a crossingless pairing is crossingless. -/
theorem IsDiagram.flipPartner {m n : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f) :
    IsDiagram (flipPartner f) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hyx hxx => ?_⟩
  · simp [CatLib.TemperleyLieb.flipPartner, h1]
  · apply h2 x.swap
    have := congrArg Sum.swap hx
    simpa [CatLib.TemperleyLieb.flipPartner] using this
  · simp only [CatLib.TemperleyLieb.flipPartner] at hyx hxx
    have e1 := boundaryPos_swap x
    have e2 := boundaryPos_swap y
    have e3 := boundaryPos_swap (f x.swap)
    have e4 := boundaryPos_swap (f y.swap)
    apply h3 (f y.swap) (f x.swap)
    · omega
    · rw [h1]; omega
    · rw [h1, h1]; omega

/-- Bottom points of the left strip keep their index. -/
theorem tensorEquiv_inl_inl {m n m' n' : ℕ} (i : Fin m) :
    tensorEquiv m n m' n' (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd m' i) := rfl

/-- Top points of the left strip keep their index. -/
theorem tensorEquiv_inl_inr {m n m' n' : ℕ} (j : Fin n) :
    tensorEquiv m n m' n' (Sum.inl (Sum.inr j)) = Sum.inr (Fin.castAdd n' j) := rfl

/-- Bottom points of the right strip are shifted by the number of bottom points on the left. -/
theorem tensorEquiv_inr_inl {m n m' n' : ℕ} (i : Fin m') :
    tensorEquiv m n m' n' (Sum.inr (Sum.inl i)) = Sum.inl (Fin.natAdd m i) := rfl

/-- Top points of the right strip are shifted by the number of top points on the left. -/
theorem tensorEquiv_inr_inr {m n m' n' : ℕ} (j : Fin n') :
    tensorEquiv m n m' n' (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd n j) := rfl

/-- Positions of the points of the left strip after juxtaposition: bottom points keep their
position, top points move past the whole right strip. -/
theorem boundaryPos_tensorEquiv_inl {m n m' n' : ℕ} (u : Fin m ⊕ Fin n) :
    boundaryPos (tensorEquiv m n m' n' (Sum.inl u)) =
      if boundaryPos u < m then boundaryPos u else boundaryPos u + (m' + n') := by
  rcases u with i | j
  · simp [tensorEquiv_inl_inl, boundaryPos]
  · rw [tensorEquiv_inl_inr, ite_eq_right (by rw [boundaryPos_inr]; exact (Nat.le_add_right _ _).not_gt),
      boundaryPos_inr,
      boundaryPos_inr, Fin.val_castAdd]
    omega

/-- Positions of the points of the right strip after juxtaposition: shifted by the number of
bottom points of the left strip. -/
theorem boundaryPos_tensorEquiv_inr {m n m' n' : ℕ} (v : Fin m' ⊕ Fin n') :
    boundaryPos (tensorEquiv m n m' n' (Sum.inr v)) = m + boundaryPos v := by
  rcases v with i | j
  · simp [tensorEquiv_inr_inl, boundaryPos]
  · simp only [tensorEquiv_inr_inr, boundaryPos, Fin.val_natAdd]
    omega

/-- The juxtaposed pairing acts on each strip by its own pairing. -/
theorem tensorPartner_apply {m n m' n' : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (w : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n')) :
    tensorPartner f g (tensorEquiv m n m' n' w) = tensorEquiv m n m' n' (Sum.map f g w) := by
  simp [tensorPartner]

/-- Two crossingless pairings placed side by side form a crossingless pairing. -/
theorem IsDiagram.tensorPartner {m n m' n' : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n'} (hf : IsDiagram f) (hg : IsDiagram g) :
    IsDiagram (tensorPartner f g) := by
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
    rw [tensorPartner_apply, tensorPartner_apply]
    rcases w with u | v <;> simp [f1, g1]
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
    rw [tensorPartner_apply] at hx
    have := (tensorEquiv m n m' n').injective hx
    rcases w with u | v
    · exact f2 u (Sum.inl_injective this)
    · exact g2 v (Sum.inr_injective this)
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
    obtain ⟨w', rfl⟩ := (tensorEquiv m n m' n').surjective y
    rw [tensorPartner_apply, tensorPartner_apply]
    rcases w with u | v <;> rcases w' with u' | v' <;>
      simp only [Sum.map_inl, Sum.map_inr, boundaryPos_tensorEquiv_inl,
          boundaryPos_tensorEquiv_inr] <;>
      intro h1 h2 h3
    · apply f3 u u' <;> split_ifs at h1 h2 h3 <;> omega
    · have := boundaryPos_lt v'
      have := boundaryPos_lt (g v')
      split_ifs at h1 h2 h3 <;> omega
    · have := boundaryPos_lt v
      have := boundaryPos_lt (g v)
      split_ifs at h1 h2 h3 <;> omega
    · exact g3 v v' (by omega) (by omega) (by omega)

/-! ### Colourings constant on the arcs -/

/-- A colouring is constant on the arcs of the identity pairing exactly when the `i`-th bottom
point and the `i`-th top point have the same colour for all `i`. -/
theorem forall_idPartner_iff {n : ℕ} {C : Type*} (c : Fin n ⊕ Fin n → C) :
    (∀ w, c (idPartner n w) = c w) ↔ ∀ i, c (Sum.inl i) = c (Sum.inr i) := by
  constructor
  · intro h i
    exact (h (Sum.inr i)).symm ▸ rfl
  · rintro h (i | i)
    · exact (h i).symm
    · exact h i

/-- A colouring is constant on the arcs of a reflected pairing exactly when the reflected
colouring is constant on the arcs of the pairing. -/
theorem forall_flipPartner_iff {m n : ℕ} {C : Type*} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (c : Fin n ⊕ Fin m → C) :
    (∀ w, c (flipPartner f w) = c w) ↔ ∀ w, c (Sum.swap (f w)) = c (Sum.swap w) := by
  constructor
  · intro h w
    simpa [CatLib.TemperleyLieb.flipPartner] using h (Sum.swap w)
  · intro h w
    simpa [CatLib.TemperleyLieb.flipPartner] using h (Sum.swap w)

/-- A colouring is constant on the arcs of two pairings placed side by side exactly when its
restrictions to the two strips are constant on the arcs of each pairing. -/
theorem forall_tensorPartner_iff {m n m' n' : ℕ} {C : Type*} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (c : Fin (m + m') ⊕ Fin (n + n') → C) :
    (∀ w, c (tensorPartner f g w) = c w) ↔
      (∀ u, c (tensorEquiv m n m' n' (Sum.inl (f u))) = c (tensorEquiv m n m' n' (Sum.inl u))) ∧
      (∀ v, c (tensorEquiv m n m' n' (Sum.inr (g v))) = c (tensorEquiv m n m' n' (Sum.inr v))) := by
  constructor
  · intro h
    exact ⟨fun u => by simpa [tensorPartner_apply] using h (tensorEquiv m n m' n' (Sum.inl u)),
      fun v => by simpa [tensorPartner_apply] using h (tensorEquiv m n m' n' (Sum.inr v))⟩
  · rintro ⟨h1, h2⟩ w
    obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rw [tensorPartner_apply]
    rcases w with u | v
    · exact h1 u
    · exact h2 v

/-- The colouring `Sum.elim X Y` of the boundary of two strips placed side by side restricts on
the left strip to the colouring by the first `m` bottom and first `n` top colours. -/
theorem elim_tensorEquiv_inl {m n m' n' : ℕ} {C : Type*} (X : Fin (m + m') → C)
    (Y : Fin (n + n') → C) (u : Fin m ⊕ Fin n) :
    Sum.elim X Y (tensorEquiv m n m' n' (Sum.inl u)) =
      Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) u := by
  rcases u with i | j
  · rw [tensorEquiv_inl_inl]; rfl
  · rw [tensorEquiv_inl_inr]; rfl

/-- The colouring `Sum.elim X Y` of the boundary of two strips placed side by side restricts on
the right strip to the colouring by the last `m'` bottom and last `n'` top colours. -/
theorem elim_tensorEquiv_inr {m n m' n' : ℕ} {C : Type*} (X : Fin (m + m') → C)
    (Y : Fin (n + n') → C) (v : Fin m' ⊕ Fin n') :
    Sum.elim X Y (tensorEquiv m n m' n' (Sum.inr v)) =
      Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) v := by
  rcases v with i | j
  · rw [tensorEquiv_inr_inl]; rfl
  · rw [tensorEquiv_inr_inr]; rfl

/-- The colouring form of juxtaposition: `Sum.elim X Y` is constant on the arcs of
`tensorPartner f g` exactly when its two halves are constant on the arcs of `f` and of `g`. -/
theorem forall_tensorPartner_elim_iff {m n m' n' : ℕ} {C : Type*}
    (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n')
    (X : Fin (m + m') → C) (Y : Fin (n + n') → C) :
    (∀ w, Sum.elim X Y (tensorPartner f g w) = Sum.elim X Y w) ↔
      (∀ u, Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) (f u) =
        Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) u) ∧
      (∀ v, Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) (g v) =
        Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) v) := by
  rw [forall_tensorPartner_iff]
  simp only [elim_tensorEquiv_inl, elim_tensorEquiv_inr]

end CatLib.TemperleyLieb
