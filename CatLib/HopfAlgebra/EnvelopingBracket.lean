/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:00:28 +08:00
-/
module

public import CatLib.HopfAlgebra.EnvelopingInsertion

/-! # The bracket relation for insertion operators

For ordered basis indices `a < j < i`, the two ways of comparing the word
`i j a …` agree by the Jacobi identity. We induct on the length of the
input word and then on the smaller index `j`. Moving `a` across an insertion
operator permits the second induction when the length stays the same.
-/

@[expose] public section
noncomputable section
namespace UniversalEnvelopingAlgebra.Ordered

variable {k L I : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [LinearOrder I] [WellFoundedLT I] (b : Module.Basis I k L)

/-- The commutator relation evaluated on a single vector of the word module. -/
private def Relation (x y : L) (v : Words k I) : Prop :=
  action b x (action b y v) = action b y (action b x v) + action b ⁅x, y⁆ v

private theorem relation_swap {x y : L} {v : Words k I} (h : Relation b x y v) :
    Relation b y x v := by
  unfold Relation at *
  rw [h, ← lie_skew y x, map_neg, LinearMap.neg_apply]
  abel

private theorem relation_basis {v : Words k I}
    (h : ∀ i j, j < i → Relation b (b i) (b j) v) (x y : L) :
    Relation b x y v := by
  have extend (z : L) (hz : ∀ i, Relation b (b i) z v) (t : L) : Relation b t z v := by
    have ht : t ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      exact hz i
    | zero => simp only [Relation, map_zero, LinearMap.zero_apply, zero_lie, add_zero]
    | add x y _ _ hx hy =>
      unfold Relation at *
      simp only [map_add, LinearMap.add_apply, add_lie, hx, hy]
      abel
    | smul c x _ hx =>
      unfold Relation at *
      simp only [map_smul, LinearMap.smul_apply, smul_lie, hx, smul_add]
  apply extend y _ x
  intro i
  apply relation_swap
  apply extend (b i) _ y
  intro j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h j i hij
  · simp only [Relation, lie_self, map_zero, LinearMap.zero_apply, add_zero]
  · exact relation_swap b (h i j hji)

private theorem relation_piece {x y : L} {n : ℕ}
    (h : ∀ w : Word I, w.val.length ≤ n → Relation b x y (word k w))
    {v : Words k I} (hv : v ∈ piece k I n) : Relation b x y v := by
  rw [piece, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    exact h w hw
  | zero => simp only [Relation, map_zero, add_zero]
  | add v w _ _ hv hw =>
    unfold Relation at *
    simp only [map_add, hv, hw]
    abel
  | smul c v _ hv =>
    unfold Relation at *
    simp only [map_smul, hv, smul_add]

/-- Resolving the overlap of two inversions uses exactly Jacobi. -/
private theorem relation_three (x y a : L) (v : Words k I)
    (short : ∀ p q, Relation b p q v)
    (hxa : Relation b x a (action b y v)) (hya : Relation b y a (action b x v)) :
    Relation b x y (action b a v) := by
  have h₁ := short y a
  have h₂ := short x a
  have h₃ := short x y
  have h₄ := short ⁅x, a⁆ y
  have h₅ := short x ⁅y, a⁆
  have h₆ := short ⁅x, y⁆ a
  unfold Relation at *
  rw [h₁, h₂, map_add, map_add, hxa, hya, h₃, map_add, h₄, h₅, h₆,
    leibniz_lie x y a, ← lie_skew y ⁅x, a⁆, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply]
  abel

private theorem relation_prepend {i j : I} (hij : j < i) (w : Word I)
    (h : (j :: w.val).Pairwise (· ≤ ·)) : Relation b (b i) (b j) (word k w) := by
  unfold Relation
  rw [action_prepend b j w h, action_swap b hij w h]

private theorem relation_word (n : ℕ) :
    ∀ w : Word I, w.val.length ≤ n → ∀ x y : L, Relation b x y (word k w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pair (j : I) : ∀ i, j < i → ∀ w : Word I,
        w.val.length ≤ n → Relation b (b i) (b j) (word k w) := by
      induction j using WellFoundedLT.induction with
      | ind j hj =>
        intro i hij w hw
        obtain ⟨_ | ⟨a, xs⟩, h⟩ := w
        · exact relation_prepend b hij _ (by simp)
        by_cases hja : j ≤ a
        · exact relation_prepend b hij _ (prepend h hja)
        let t : Word I := ⟨xs, (List.pairwise_cons.mp h).2⟩
        have haj := lt_of_not_ge hja
        have short := ih xs.length (Nat.lt_of_succ_le hw) t le_rfl
        have move (p q : I) (hap : a < p) :
            Relation b (b p) (b a) (action b (b q) (word k t)) := by
          refine relation_piece b ?_ (action_word_mem b q t)
          exact fun u hu => hj a haj p hap u (hu.trans hw)
        rw [← action_prepend b a t h]
        exact relation_three b (b i) (b j) (b a) (word k t) short
          (move i j (haj.trans hij)) (move j i haj)
    intro w hw
    exact relation_basis b (fun i j hij => pair j i hij w hw)

/-- The commutator of two insertion operators inserts the Lie bracket. -/
theorem action_lie (x y : L) :
    action b ⁅x, y⁆ = action b x * action b y - action b y * action b x := by
  apply Finsupp.lhom_ext
  intro w c
  have h := relation_word b w.val.length w le_rfl x y
  rw [show Finsupp.single w c = c • word k w by
    rw [word, Finsupp.smul_single, smul_eq_mul, mul_one]]
  rw [map_smul, map_smul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  unfold Relation at h
  rw [h, add_sub_cancel_left]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The representation obtained by inserting Lie generators in ordered words. -/
def representation : L →ₗ⁅k⁆ Module.End k (Words k I) where
  toLinearMap := action b
  map_lie' {x y} := action_lie b x y

end UniversalEnvelopingAlgebra.Ordered
