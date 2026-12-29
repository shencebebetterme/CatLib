/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:25:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # The loop scalar of a self-dual Schur object

Closing the evaluation of a self-pairing by its own coevaluation
does not require a pivotal structure. On a Schur object the result is
independent of the self-pairing, and is preserved by linear strong
monoidal functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.SelfPairing
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {k C D : Type*} [Field k] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {X Y : C}

theorem transport (e : X ≅ Y) (p : ExactPairing X X) :
    ∃ r : ExactPairing Y Y, r.coevaluation' ≫ r.evaluation' = p.coevaluation' ≫ p.evaluation' := by
  let := p
  refine ⟨exactPairingCongr e.symm e.symm, ?_⟩
  change ((p.coevaluation' ≫ X ◁ e.hom) ≫ e.hom ▷ Y) ≫
    Y ◁ e.inv ≫ e.inv ▷ X ≫ p.evaluation' = _
  simp only [Category.assoc, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, id_whiskerRight]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem loop_eq (p q : ExactPairing X X)
    (scalar : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    p.coevaluation' ≫ p.evaluation' = q.coevaluation' ≫ q.evaluation' := by
  have a := rightDualIso_evaluation p q
  have b := rightDualIso_coevaluation p q
  obtain ⟨c,hc⟩ := scalar (rightDualIso p q).hom
  rw [← a, ← b, Category.assoc, hc]
  simp

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (F : C ⥤ D) [F.Monoidal] [F.Linear k]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem map_loop (p : ExactPairing X X) (a : k)
    (h : p.coevaluation' ≫ p.evaluation' = a • 𝟙 (𝟙_ C)) :
    letI := p
    (mapExactPairing F X X).coevaluation' ≫ (mapExactPairing F X X).evaluation' =
      a • 𝟙 (𝟙_ D) := by
  let := p
  change (ε F ≫ F.map p.coevaluation' ≫ δ F X X) ≫
    μ F X X ≫ F.map p.evaluation' ≫ η F = _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc,
    ← Category.assoc (F.map _), ← F.map_comp, h]
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem map (p : ExactPairing X X) (a : k)
    (h : p.coevaluation' ≫ p.evaluation' = a • 𝟙 (𝟙_ C)) :
    ∃ r : ExactPairing (F.obj X) (F.obj X),
      r.coevaluation' ≫ r.evaluation' = a • 𝟙 (𝟙_ D) := by
  let := p
  exact ⟨mapExactPairing F X X,map_loop F p a h⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The same scalar closes every pairing on a Schur object isomorphic
to the image of the original one. -/
theorem map_iso {Z : D} [p : ExactPairing X X] [q : ExactPairing Z Z] {a : k}
    (e : F.obj X ≅ Z) (scalar : ∀ f : Z ⟶ Z, ∃ c : k, f = c • 𝟙 Z)
    (h : η_ X X ≫ ε_ X X = a • 𝟙 (𝟙_ C)) :
    η_ Z Z ≫ ε_ Z Z = a • 𝟙 (𝟙_ D) := by
  obtain ⟨r,hr⟩ := map F p a h
  obtain ⟨s,hs⟩ := transport e r
  exact (loop_eq q s scalar).trans (hs.trans hr)

end CatLib.SelfPairing
