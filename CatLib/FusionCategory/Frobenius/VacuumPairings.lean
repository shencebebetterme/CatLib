/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:02:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordPartner
public import CatLib.FusionCategory.Frobenius.VacuumCoordinates

/-! # Choosing the structural scalars for a family of exact pairings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules FusionTree
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


theorem nonzero_pair {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {X Y : C} [Simple X]
    (a : ExactPairing X Y) : a.coevaluation' ≠ 0 ∧ a.evaluation' ≠ 0 := by
  have e := congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) a.evaluation_coevaluation'
  constructor
  · intro h
    apply id_nonzero X
    simpa [h] using e.symm
  · intro h
    apply id_nonzero X
    simpa [h] using e.symm

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)

abbrev Pairings := ∀ i, ExactPairing (P.line i) (P.line (P.dual i))

namespace Pairings
variable (q : Pairings P)

@[instance_reducible] def atDual (i j : I) (e : j = P.dual i) : ExactPairing (P.line i) (P.line j) := by
  subst j
  exact q i

def partner (i : I) : Partner P.line (leaf i) := ⟨leaf (P.dual i),q i⟩

def Realizes (cup cap : I → ℂˣ) : Prop :=
  ∀ i, (q i).coevaluation' =
      (cup i).val • (reference P i (P.dual i)).col N.unit (vacuumSlot P i) ∧
    (atDual P q (P.dual i) i (P.invol i).symm).evaluation' =
      (cap i).val • (reference P i (P.dual i)).row N.unit (vacuumSlot P i)

theorem scalars : ∃ cup cap, Realizes P q cup cap := by
  choose cup hcup using fun i =>
    TreeFrame.unit_col (k := ℂ) (labels P).injective (reference P i (P.dual i)) N.unit
      (vacuumSlot P i) (unique_vacuum P i) _ (nonzero_pair (q i)).1
  choose cap hcap using fun i =>
    TreeFrame.unit_row (k := ℂ) (labels P).injective (reference P i (P.dual i)) N.unit
      (vacuumSlot P i) (unique_vacuum P i) _
      (nonzero_pair (atDual P q (P.dual i) i (P.invol i).symm)).2
  exact ⟨cup,cap,fun i => ⟨hcup i,hcap i⟩⟩

variable [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (hr : Realizes P q cup cap)
    (h : WordLattice p δ (moves P cup cap) w l)
include hr h

theorem evaluation (i j : I) (e : j = P.dual i) :
    SmallMap h (node (leaf j) (leaf i)) (leaf N.unit) (atDual P q i j e).evaluation' := by
  have r : i = P.dual j := by rw [e, P.invol]
  subst i
  rw [(hr j).2]
  exact h.fixed (.cap j)

theorem small (i : I) : SmallPartner h (partner P q i) := by
  refine ⟨?_,evaluation P q hr h i (P.dual i) rfl⟩
  change SmallMap h (leaf N.unit) (node (leaf i) (leaf (P.dual i))) (q i).coevaluation'
  rw [(hr i).1]
  exact h.fixed (.cup i)

theorem mates : SumFrame.Mates (Partner.extend (partner P q)) l w :=
  SmallPartner.mates h (partner P q) (small P q hr h)

end Pairings
end CatLib.Frobenius.BraidCoordinates
