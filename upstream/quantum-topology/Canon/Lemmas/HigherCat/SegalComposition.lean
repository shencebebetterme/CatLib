/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.HigherCat.KanFibration

@[expose] public section
/-! # Composition in a Segal space -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

variable {E E' B F F' X X' Y Y' Z : SSet.{u}}

/-! ### Homotopy fibre products and strict pullbacks along Kan fibrations -/

/-- The homotopy fibre product of `f` and `g'` is the pullback along `b` of the homotopy fibre
product of `f` and `g`, when `g'` is the composite of `b` and `g`. -/
theorem isPullback_hoPullback_map_snd_of_eq (b : Y' ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) {g' : Y' ⟶ Z}
    (hg : g' ≫ 𝟙 Z = b ≫ g) :
    IsPullback (hoPullback.map (f := f) (g := g') (f' := f) (g' := g) (𝟙 X) b (𝟙 Z) (by simp) hg)
      (hoPullback.snd f g') (hoPullback.snd f g) b := by
  obtain rfl : g' = b ≫ g := by rw [← hg, Category.comp_id]
  exact isPullback_hoPullback_map_snd b f g

/-- Invariance of the homotopy fibre product in its second variable. Let `b : Y' ⟶ Y` be a weak
homotopy equivalence between Kan complexes, and let `f : X ⟶ Z` and `g : Y ⟶ Z` be maps with
`X` and `Z` Kan complexes. Then the induced map from the homotopy fibre product of `f` and
`b ≫ g` to that of `f` and `g` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_map_snd {b : Y' ⟶ Y} (hb : IsWeakEquivalence b)
    (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X] [SSet.KanComplex Y'] [SSet.KanComplex Y]
    [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 X) b (𝟙 Z)
      (by simp) (by simp)) := by
  obtain ⟨c, hbc, hcb⟩ := hb.exists_homotopyInverse
  have := fibration_hoPullback_snd f g
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse c hbc hcb
    (isPullback_hoPullback_map_snd b f g)

/-- Invariance of the homotopy fibre product in both variables: weak homotopy equivalences
`α : X' ⟶ X` and `β : Y' ⟶ Y` of Kan complexes over a Kan complex `Z` induce a weak homotopy
equivalence of homotopy fibre products. -/
theorem isWeakEquivalence_hoPullback_map {α : X' ⟶ X} {β : Y' ⟶ Y} (hα : IsWeakEquivalence α)
    (hβ : IsWeakEquivalence β) {f' : X' ⟶ Z} {g' : Y' ⟶ Z} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f' ≫ 𝟙 Z = α ≫ f) (hg : g' ≫ 𝟙 Z = β ≫ g) [SSet.KanComplex X'] [SSet.KanComplex X]
    [SSet.KanComplex Y'] [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.map α β (𝟙 Z) hf hg) := by
  obtain rfl : f' = α ≫ f := by rw [← hf, Category.comp_id]
  obtain rfl : g' = β ≫ g := by rw [← hg, Category.comp_id]
  have h₁ := isWeakEquivalence_hoPullback_map_fst hα f (β ≫ g)
  have h₂ := isWeakEquivalence_hoPullback_map_snd hβ f g
  have e : hoPullback.map α β (𝟙 Z) hf hg =
      hoPullback.map (f := α ≫ f) (g := β ≫ g) (f' := f) (g' := β ≫ g) α (𝟙 Y') (𝟙 Z)
          (by simp) (by simp) ≫
        hoPullback.map (f := f) (g := β ≫ g) (f' := f) (g' := g) (𝟙 X) β (𝟙 Z)
          (by simp) (by simp) :=
    hoPullback.hom_ext (by simp) (by simp) (by simp)
  rw [e]
  exact h₁.comp h₂

/-- A strict pullback along a Kan fibration is a homotopy pullback: if `p : E ⟶ B` is a Kan
fibration and `F` is the pullback of `p` along `g : Y ⟶ B`, the comparison map from `F` to the
homotopy fibre product of `g` and `p` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback {p : E ⟶ B} [Fibration p] {g : Y ⟶ B}
    {k : F ⟶ E} {q : F ⟶ Y} (sq : IsPullback k q p g) :
    IsWeakEquivalence (hoPullback.lift (a := q) (b := k) (f := g) (g := p) sq.w.symm) := by
  have key : ∀ (p' : E ⟶ B) (hp : p' = p ≫ 𝟙 B) (w : q ≫ g = k ≫ p'),
      IsWeakEquivalence (hoPullback.lift (a := q) (b := k) (f := g) (g := p') w) := by
    intro p' hp w
    subst hp
    have sqP := isPullback_hoPullback_map_snd p g (𝟙 B)
    have : Fibration (hoPullback.map (f := g) (g := p ≫ 𝟙 B) (f' := g) (g' := 𝟙 B) (𝟙 Y) p (𝟙 B)
        (by simp) (by simp)) := fibration_of_isPullback sqP.flip
    have hcomm : hoPullback.lift (a := q) (b := k) (f := g) (g := p ≫ 𝟙 B) w ≫
          hoPullback.map (f := g) (g := p ≫ 𝟙 B) (f' := g) (g' := 𝟙 B) (𝟙 Y) p (𝟙 B)
            (by simp) (by simp) =
        q ≫ hoPullback.lift (a := 𝟙 Y) (b := g) (f := g) (g := 𝟙 B) (by simp) := by
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ rfl sq.w
    have sqL : IsPullback (hoPullback.lift (a := q) (b := k) (f := g) (g := p ≫ 𝟙 B) w) q
        (hoPullback.map (f := g) (g := p ≫ 𝟙 B) (f' := g) (g' := 𝟙 B) (𝟙 Y) p (𝟙 B)
          (by simp) (by simp))
        (hoPullback.lift (a := 𝟙 Y) (b := g) (f := g) (g := 𝟙 B) (by simp)) := by
      refine IsPullback.of_right ?_ hcomm sqP.flip
      rw [hoPullback.lift_snd, hoPullback.lift_snd]
      exact sq
    refine isWeakEquivalence_of_isPullback_of_homotopyInverse (hoPullback.fst g (𝟙 B)) ?_ ?_ sqL
    · rw [hoPullback.lift_fst]
    · refine HomotopyClass.mk_eq_of_homotopy
        { h := hoPullback.deformation g
          h₀ := hoPullback.ι₀_deformation g
          h₁ := hoPullback.ι₁_deformation g
          rel := ?_ }
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  exact key p (Category.comp_id p).symm _

/-- A weak homotopy equivalence between Kan fibrations over the same base induces weak homotopy
equivalences between their base changes. Let `p : E ⟶ B` and `p' : E' ⟶ B` be Kan fibrations
of Kan complexes and `φ : E' ⟶ E` a weak homotopy equivalence over `B`. For a map `g : Y ⟶ B`
from a Kan complex, any map from the pullback of `p'` along `g` to the pullback of `p` along `g`
that is compatible with `φ` and with the projections to `Y` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isPullback_of_isPullback {p : E ⟶ B} {p' : E' ⟶ B} [Fibration p]
    [Fibration p'] {φ : E' ⟶ E} (hφ : IsWeakEquivalence φ) (hp : φ ≫ p = p') {g : Y ⟶ B}
    {k : F ⟶ E} {q : F ⟶ Y} {k' : F' ⟶ E'} {q' : F' ⟶ Y} (sq : IsPullback k q p g)
    (sq' : IsPullback k' q' p' g) {ψ : F' ⟶ F} (hk : ψ ≫ k = k' ≫ φ) (hq : ψ ≫ q = q')
    [SSet.KanComplex E] [SSet.KanComplex E'] [SSet.KanComplex Y] [SSet.KanComplex B] :
    IsWeakEquivalence ψ := by
  subst hp
  have h := isWeakEquivalence_hoPullback_lift_of_isPullback sq
  have h' := isWeakEquivalence_hoPullback_lift_of_isPullback sq'
  have hμ := isWeakEquivalence_hoPullback_map_snd hφ g p
  have e : ψ ≫ hoPullback.lift (a := q) (b := k) (f := g) (g := p) sq.w.symm =
      hoPullback.lift (a := q') (b := k') (f := g) (g := φ ≫ p) sq'.w.symm ≫
        hoPullback.map (f := g) (g := φ ≫ p) (f' := g) (g' := p) (𝟙 Y) φ (𝟙 B)
          (by simp) (by simp) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (by rw [hq, Category.comp_id]) hk
  exact h.of_comp_right (e ▸ h'.comp hμ)

/-! ### Products -/

/-! ### Homotopy fibres of a map into a product of path fibrations -/

/-! ### Gluing along a middle object -/

/-! ### Composition in a Segal space -/

/-! ### Identity arrows -/

/-- The space of paths in a Kan complex `Z` that end at a value of a map `g : Y ⟶ Z` is weakly
equivalent to `Y`: the projection from the homotopy fibre product of the identity of `Z` and
`g` to `Y` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_snd_id (g : Y ⟶ Z) [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.snd (𝟙 Z) g) := by
  have : SSet.KanComplex (hoPullback (𝟙 Z) (𝟙 Z)) := kanComplex_hoPullback _ _
  have := fibration_hoPullback_snd (𝟙 Z) (𝟙 Z)
  have hφ : IsWeakEquivalence (hoPullback.snd (𝟙 Z) (𝟙 Z)) :=
    (isWeakEquivalence_hoPullback_lift_id (𝟙 Z)).of_comp_left
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_id Z)
  have sq' := isPullback_hoPullback_map_snd_of_eq g (𝟙 Z) (𝟙 Z) (g' := g) rfl
  exact isWeakEquivalence_of_isPullback_of_isPullback hφ (Category.comp_id _)
    (IsPullback.id_vert g) sq' sq'.w.symm (Category.comp_id _)

end HigherCat
