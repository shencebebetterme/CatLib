/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:00:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordBall

/-! # Bounding every mate from the two maps on each simple label -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules FusionTree
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {P : N.RigidForm ℂ} [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (h : WordLattice p δ (moves P cup cap) w l)

def SmallPartner {i : FusionTree I} (a : Partner P.line i) :=
  SmallMap h (leaf N.unit) (node i a.word) a.duality.coevaluation' ∧
  SmallMap h (node a.word i) (leaf N.unit) a.duality.evaluation'

namespace SmallPartner
open SmallMap
variable {i j : FusionTree I} {a : Partner P.line i} {b : Partner P.line j}

theorem tensor (ha : SmallPartner h a) (hb : SmallPartner h b) :
    SmallPartner h (a.tensor b) := by
  constructor
  · rw [Partner.tensor_cup]
    have h₁ := comp h ha.1 (comp h (wr h (rightInv h i) a.word)
      (comp h (wr h (wl h i hb.1) a.word)
      (comp h (assoc h i (node j b.word) a.word)
      (comp h (wl h i (assoc h j b.word a.word)) (assocInv h i j (node b.word a.word))))))
    exact h₁
  · rw [Partner.tensor_eval]
    have h₂ := comp h (assoc h b.word a.word (node i j))
        (comp h (wl h b.word (assocInv h a.word i j))
      (comp h (wl h b.word (wr h ha.2 j)) (comp h (wl h b.word (left h j)) hb.2)))
    exact h₂

theorem mate (ha : SmallPartner h a) (hb : SmallPartner h b)
    {f : i.obj P.line ⟶ j.obj P.line} (hf : SmallMap h i j f) :
    SmallMap h b.word a.word (Paired.mate a.duality b.duality f) := by
  have h₃ := comp h (rightInv h b.word)
    (comp h (wl h b.word ha.1)
    (comp h (wl h b.word (wr h hf a.word))
    (comp h (assocInv h b.word j a.word)
    (comp h (wr h hb.2 a.word) (left h a.word)))))
  exact h₃

variable (s : ∀ i, Partner P.line (leaf i)) (hs : ∀ i, SmallPartner h (s i))
include hs

theorem extend (x : FusionTree I) : SmallPartner h (Partner.extend s x) := by
  induction x with
  | leaf i => exact hs i
  | node i j hi hj => exact tensor h hi hj

theorem mates : SumFrame.Mates (Partner.extend s) l w :=
  fun i j _ hf => mate h (extend h s hs i) (extend h s hs j) hf

end SmallPartner
end CatLib.Frobenius.BraidCoordinates
