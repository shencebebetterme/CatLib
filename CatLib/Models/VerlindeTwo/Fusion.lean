/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:47:04 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Overlap
public import CatLib.FusionCategory.Grading.PrimeSquareTransfer

/-! # The two level-two quantum recouplings

The truncated tensor product of alcove modules is encoded by its
multiplicity spaces, with the associator given by the overlaps of
Clebsch–Gordan channels. The explicit computation identifies every
entry with a normalized Tambara–Yamagami matrix. This transports
the pentagon and inverse relations without recomputing either.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory TambaraYamagami FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

theorem coefficient_eq (a b c d u v : Weight) :
    coefficient q a b c d u v =
    fSymbol (isingPairing k) (isingTau (-q) (neg_primitive hq))
      (label a) (label b) (label c) (label d) (label u) (label v) := by
  unfold coefficient
  split
  next h => exact overlap_eq hq _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  next h =>
    simp only [channel_iff, ne_eq, not_and_or, not_not] at h
    exact (fSymbol_eq_zero_of_fusion_eq_zero _ _ h).symm

local notation "L" => Label (ZMod 2)
local notation "N" => rules (ZMod 2)

def changeOfBasis (q : k) (a b c d : L) (u v : Path L Unit) : k :=
  coefficient q (weight a) (weight b) (weight c) (weight d) (weight u.1) (weight v.1)

local notation "T" => recoupling (isingPairing k) (isingTau (-q) (neg_primitive hq))

theorem changeOfBasis_eq : changeOfBasis q = (T).F := by
  funext a b c d u v
  rw [changeOfBasis,coefficient_eq hq]
  simp only [label_weight]
  rfl

/-- Replacing the forward coefficients by a pointwise-equal formula
preserves all recoupling identities. -/
def withForward (A : (N).Recoupling k)
    (F : L → L → L → L → Path L Unit → Path L Unit → k) (e : F = A.F) :
    (N).Recoupling k where
  F := F
  G := A.G
  supportF := by rw [e]; exact A.supportF
  supportG := A.supportG
  rows := by rw [e]; exact A.rows
  columns := by rw [e]; exact A.columns
  triangle := by rw [e]; exact A.triangle
  pentagon := by rw [e]; exact A.pentagon

/-- The level-two recoupling on the three alcove labels. -/
def quantumRecoupling : (N).Recoupling k :=
  withForward (T) (changeOfBasis q) (changeOfBasis_eq hq)

theorem quantumRecoupling_F : (quantumRecoupling hq).F = changeOfBasis q := rfl

omit [CharZero k] in
private theorem withForward_eq (A : (N).Recoupling k)
    (F : L → L → L → L → Path L Unit → Path L Unit → k) (e : F = A.F) :
    withForward A F e = A := by
  subst F
  rfl

theorem quantumRecoupling_eq : quantumRecoupling hq = T :=
  withForward_eq _ _ _

/-- Level two in the truncated-tensor-product presentation. -/
abbrev Reduced := (quantumRecoupling hq).Space

/-- Every nonpointed exceptional category of 9.14.9 is realized with
the level-two recoupling, with a primitive eighth root as parameter. -/
theorem prime_square [IsAlgClosed k] {C : Type*} [CategoryTheory.Category.{0} C]
    [FusionCategory k C] {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) :
    IsPointedTensorCategory (C := C) ∨
      (p = 2 ∧ ∃ (r : k) (hr : IsPrimitiveRoot r 8) (E : C ≌ Reduced hr),
        Nonempty E.functor.Monoidal ∧ E.functor.Linear k) := by
  rcases FusionGrading.prime_square_classification_of_charZero k hp dim with
    h | ⟨two,r,hr,E,m,l⟩
  · exact Or.inl h
  refine Or.inr ⟨two,-r,neg_primitive hr,?_⟩
  have e : quantumRecoupling (neg_primitive hr) =
      recoupling (isingPairing k) (isingTau r hr) := by
    rw [quantumRecoupling_eq]
    simp only [isingTau,neg_neg]
  unfold Reduced
  rw [e]
  exact ⟨E,m,l⟩

end CatLib.VerlindeTwo
