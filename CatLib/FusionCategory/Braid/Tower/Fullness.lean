/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:32:26 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Bridge
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Full endomorphism algebras from paths in the fusion graph -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open ArtinBraid MonoidalPreadditive MonoidalLinear BraidedCategory
variable {i j k z x : SimpleClass C} {r : RibbonStructure C}

open TensorLink

/-- Any two paths to a new endpoint either agree at their penultimate
vertex or can be mixed by a two-step crossing. -/
def Connected (r : RibbonStructure C) (x : SimpleClass C) : Prop :=
  ∀ (n : ℕ) (i j k : SimpleClass C), ¬ Occurs (tower x.rep n) i →
    Occurs (tower x.rep (n+1)) j → Occurs (tower x.rep (n+1)) k →
    Edge x.rep j i → Edge x.rep k i → j ≠ k →
      ∃ z, Occurs (tower x.rep n) z ∧ TwoPaths r x z i j k

theorem next_twist {R : ((Z ⊗ x.rep) ⊗ x.rep ⟶ (Z ⊗ x.rep) ⊗ x.rep) → Prop}
    (r : RibbonStructure C) (h : Closed R) (hc : R (lastCrossing x.rep Z).hom)
    (prev : ∀ p : Z ⊗ x.rep ⟶ Z ⊗ x.rep, R (p ▷ x.rep)) :
    R (r.θ.hom.app ((Z ⊗ x.rep) ⊗ x.rep)) := by
  have mono :
      (doubleBraiding (Z ⊗ x.rep) x.rep).hom =
      (lastCrossing x.rep Z).hom ≫ (doubleBraiding Z x.rep).hom ▷ x.rep ≫
        (lastCrossing x.rep Z).hom := by
    simp only [doubleBraiding, Iso.trans_hom, lastCrossing, Iso.symm_hom,
      whiskerLeftIso_hom, braiding_tensor_left_hom, braiding_tensor_right_hom, comp_whiskerRight]
    monoidal
  rw [r.tensor,mono,← twistScalar_smul_id ℂ r x,MonoidalCategory.tensorHom_def,
    whiskerLeft_smul,whiskerLeft_id,Linear.comp_smul,comp_id,Linear.comp_smul]
  exact h.smul _ (h.comp (h.comp hc (h.comp (prev _) hc)) (prev _))

omit [BraidedCategory C] in
theorem Closed.simple [Simple X] {R : (X ⟶ X) → Prop} (h : Closed R) (f : X ⟶ X) : R f := by
  obtain ⟨c,e⟩ := (split_of_isAlgClosed C ℂ X).surjective (End.of f)
  have eq : c • 𝟙 X = f := by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom e
  rw [← eq]
  exact h.smul _ h.id

/-- For each block, either factor through a known endomorphism or mix all paths.
The second option alone can work even for a non-self-dual generator. -/
theorem full_by_paths
    (sep : ∀ (n : ℕ) (j : L), Occurs (tower x.rep (n+1)) j →
      ∀ i k, Edge x.rep j i → Edge x.rep j k →
        twistScalar ℂ r k = twistScalar ℂ r i → k = i)
    (m : ∀ (n : ℕ) (j : L), Occurs (tower x.rep (n+1)) j →
      ∀ i : L, fusionMultiplicity ℂ j.rep x.rep i.rep ≤ 1)
    (R : ∀ n, (tower x.rep n ⟶ tower x.rep n) → Prop)
    (h : ∀ n, Closed (R n))
    (up : ∀ n f, R n f → R (n+1) (f ▷ x.rep))
    (cross : ∀ n, R (n+2) (lastCrossing x.rep (tower x.rep n)).hom)
    (paths : ∀ (n : ℕ) (i : L) (p : tower x.rep (n+2) ⟶ i.rep)
      (q : i.rep ⟶ tower x.rep (n+2)),
      (∀ a : tower x.rep (n+1) ⟶ tower x.rep (n+1), R (n+2) (a ▷ x.rep)) →
      R (n+2) (p ≫ q) ∨ ∀ j k, Occurs (tower x.rep (n+1)) j →
        Occurs (tower x.rep (n+1)) k → Edge x.rep j i → Edge x.rep k i → j ≠ k →
          ∃ z, Occurs (tower x.rep n) z ∧ TwoPaths r x z i j k)
    (n : ℕ) (f : tower x.rep n ⟶ tower x.rep n) : R n f := by
  induction n with
  | zero =>
    let : Simple (tower x.rep 0) := FusionCategory.simpleUnit ℂ
    exact (h 0).simple _
  | succ n ih =>
    cases n with
    | zero =>
      let : Simple (tower x.rep 1) := Simple.of_iso (λ_ x.rep)
      exact (h 1).simple _
    | succ n =>
      let Z := tower x.rep n
      let P : ((Z ⊗ x.rep) ⊗ x.rep ⟶ (Z ⊗ x.rep) ⊗ x.rep) → Prop := R (n+2)
      have cl : Closed P := h _
      have prev (p : Z ⊗ x.rep ⟶ Z ⊗ x.rep) : P (p ▷ x.rep) := up (n+1) p (ih p)
      have tw := next_twist r cl (cross n) prev
      apply full_of_corners cl _ f
      intro i p q
      rcases paths n i p q prev with done | mix
      · exact .inl done
      right
      intro j k a b s t
      have diag (j : L) (a : Occurs (Z ⊗ x.rep) j) (s : Edge x.rep j i) : Corner P i j j :=
        diagonal_local cl tw (fun k => sep n j a i k s) prev (m n j a i)
      by_cases eq : j = k
      · subst k; exact diag j a s
      obtain ⟨z,hz,mix⟩ := mix j k a b s t eq
      exact mix.corner cl hz (cross n) (diag j a s) (diag k b t) s t

/-- With twists separating the successors at each vertex, multiplicity-free edges and the path test,
adjacent crossings and contractions generate all endomorphisms in every degree. -/
theorem full_local [ExactPairing x.rep x.rep]
    (sep : ∀ (n : ℕ) (j : L), Occurs (tower x.rep (n+1)) j →
      ∀ i k, Edge x.rep j i → Edge x.rep j k →
        twistScalar ℂ r k = twistScalar ℂ r i → k = i)
    (m : ∀ (n : ℕ) (j : L), Occurs (tower x.rep (n+1)) j →
      ∀ i : L, fusionMultiplicity ℂ j.rep x.rep i.rep ≤ 1)
    (paths : Connected r x) (R : ∀ n, (tower x.rep n ⟶ tower x.rep n) → Prop)
    (h : ∀ n, Closed (R n))
    (up : ∀ n f, R n f → R (n+1) (f ▷ x.rep))
    (cross : ∀ n, R (n+2) (lastCrossing x.rep (tower x.rep n)).hom)
    (cap : ∀ n, R (n+2) (contract x.rep (tower x.rep n)))
    (n : ℕ) (f : tower x.rep n ⟶ tower x.rep n) : R n f := by
  refine full_by_paths sep m R h up cross ?_ n f
  intro d i p q prev
  by_cases e : Occurs (tower x.rep d) i
  · exact .inl (old_block (h (d+2)) (cap d) prev e p q)
  exact .inr (fun j k => paths d i j k e)

theorem full [ExactPairing x.rep x.rep] (sep : Function.Injective (twistScalar ℂ r))
    (m : ∀ j i : SimpleClass C, fusionMultiplicity ℂ j.rep x.rep i.rep ≤ 1)
    (paths : Connected r x) (R : ∀ n, (tower x.rep n ⟶ tower x.rep n) → Prop)
    (h : ∀ n, Closed (R n))
    (up : ∀ n f, R n f → R (n+1) (f ▷ x.rep))
    (cross : ∀ n, R (n+2) (lastCrossing x.rep (tower x.rep n)).hom)
    (cap : ∀ n, R (n+2) (contract x.rep (tower x.rep n)))
    (n : ℕ) (f : tower x.rep n ⟶ tower x.rep n) : R n f :=
  full_local (fun _ _ _ _ _ _ _ => @sep _ _) (fun _ j _ => m j) paths R h up cross cap n f

end CatLib.BraidTower
