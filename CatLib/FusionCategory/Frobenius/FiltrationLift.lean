/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:36:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EndpointLoss
public import CatLib.FusionCategory.Frobenius.FiltrationPath
public import CatLib.FusionCategory.Frobenius.SourceFrames

/-! # Scalar lifts from a comparison of two filtrations

This is the final contradiction of Lemma 7.1 in Hexagon 2612.01644v2.
The filtration criterion specifies refinement data and two endpoint
norms on the same multiplicity spaces. The alternative proof in
`FrameLift` starts directly from a word frame.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory
open scoped NNReal

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word}
    {p : PivotalStructure C} {v : AbsoluteValue k ℝ≥0}
    {I : Type*} [Fintype I] {D : SimpleClass C → C} {B : C}

namespace WordCoordinates
variable (t : WordCoordinates s p v)

/-- A sufficient condition for scalar lifting. The outer
subquotients at each node must realize the endpoint determinant
difference. The width of the comparison may depend on the quotient
and on the number of contractions, but not on the path length. -/
def HasFiltrations (B : C) (D : SimpleClass C → C) (u : ∀ j, D j ⟶ j.rep) : Prop :=
  ∀ {P}, Word P → ∀ (q : P ⟶ B), Epi q → ∀ n : ℕ, 0 < n →
    ∃ H ξ : ℝ, 0 < ξ ∧ ∀ m : ℕ, 0 < m →
      ∃ a : FiltrationPath n m H ξ, ∀ i < m, ∀ U : a.W i,
        ∃ e : t.Endpoints q n D u, e.loss = a.value i U 0 - a.value i U n

/-- Project onto the entire middle tensor power once. The projection
cost is fixed while the contraction gain grows linearly in the length.
The refinement argument controls all the losses at one step. -/
theorem scalarLifts_of_filtrations {F : I → C}
    (frame : WordFrame Word F p v)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p v t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hn : 𝟙 B ≠ 0) (hd : ∀ j, Word (D j)) (u : ∀ j, D j ⟶ j.rep) [∀ j, Epi (u j)]
    (paths : t.HasFiltrations B D u) : t.norm.HasScalarLifts B := by
  rw [t.scalarLifts_iff_no_gain]
  intro P hp q hq d gain
  by_contra! hd₁
  have hp' : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd₁)
  have h (n : ℕ) : ∃ A : ℝ, 0 < n → ∀ m : ℕ, 0 < m →
      n * Real.log d - Real.log (t.K ^ 18 : ℝ≥0) ≤ A / m := by
    by_cases hn' : 0 < n
    · obtain ⟨H, ξ, hξ, path⟩ := paths hp q hq n hn'
      obtain ⟨r, hr, bound⟩ := t.exists_repeated_projection frame ht hb hp q hn D hd u n
      refine ⟨2 * H * ξ, fun _ m hm ↦ ?_⟩
      obtain ⟨a, he⟩ := path m hm
      obtain ⟨i, hi, U, hu⟩ := a.exists_step hm hξ
      obtain ⟨e, h₀⟩ := he i hi U
      exact (e.loss_ge t.norm_nonarchimedean hp hd (zero_lt_one.trans hd₁) gain
        r hr bound).trans (h₀.le.trans hu)
    · exact ⟨0, fun h' ↦ (hn' h').elim⟩
  choose A hA using h
  exact hp'.not_ge (contraction_gain_nonpos _ _ A hA)

end WordCoordinates

variable {E : Type*} [Category* E] [FusionCategory k E] {F : E ⥤ C}
    [F.Additive] [F.Linear k] [F.Monoidal] {J : I → E}

/-- Descent from source coordinates with the scalar-lift implication
available simultaneously for all nonzero objects. -/
theorem SourceFrames.exists_coordinates_with_lifts (d : SourceFrames F J s v)
    (p : PivotalStructure C) (hv : IsNonarchimedean v)
    (cup : ∀ {U}, Word U → s.good (η_ U (Uᘁ)))
    (eval : ∀ {U}, Word U → s.good (ε_ U (Uᘁ)))
    (leftInv : ∀ {U}, Word U → s.good (λ_ U).inv)
    (right : ∀ {U}, Word U → s.good (ρ_ U).hom)
    (rightInv : ∀ {U}, Word U → s.good (ρ_ U).inv)
    (cap : ∀ {U}, Word U → s.good (FusionCenter.pivotalCap p U))
    (hd : ∀ j, Word (D j)) (u : ∀ j, D j ⟶ j.rep) [∀ j, Epi (u j)] :
    ∃ t : WordCoordinates s p v, (∀ {A B} (f : A ⟶ B), t.b f = (d.target p hv).b f) ∧
      ∀ B, 𝟙 B ≠ 0 → t.HasFiltrations B D u → t.norm.HasScalarLifts B := by
  obtain ⟨t, ht⟩ := d.exists_coordinates p hv cup eval leftInv right rightInv cap
  exact ⟨t, ht, fun _ hn ↦ t.scalarLifts_of_filtrations (d.target p hv) rfl
    (fun _ _ ↦ ht) hn hd u⟩

end CatLib.Frobenius
