/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:13:37 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.FusionMultiplicity.SlotVertex
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # The loop on a self-dual line in a pseudo-unitary recoupling category

The squared scalar depends only on the fusion table, even when neither
duality pairing is normalized or assumed compatible with a dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The square of a self-pairing trace is the squared norm of the simple. -/
theorem IsPseudoUnitary.self_pairing_sq {C : Type*} [Category* C] [FusionCategory ℂ C]
    (pu : IsPseudoUnitary C) {X : C} [Simple X] (p : ExactPairing X X) :
    pairingTrace ℂ p p ^ 2 = (fusionFPDim ℂ X : ℂ) ^ 2 := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨q,_,_⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  rw [pow_two]
  exact (pairingNorm_eq ℂ p p (q.iso.app X)).trans (squaredNorm_eq_fpDim_sq pu _)

namespace FusionMultiplicity.Rules.Recoupling
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (A B : N.Recoupling ℂ) [RigidCategory A.Space] [RigidCategory B.Space]

theorem line_fpDim_eq (i : I) : fusionFPDim ℂ (A.simpleLine i) = fusionFPDim ℂ (B.simpleLine i) := by
  let := FusionCategory.ofExisting ℂ A.Space
  let := FusionCategory.ofExisting ℂ B.Space
  let e := (Fintype.equivFin I).symm
  obtain ⟨j,rfl⟩ := e.surjective i
  let a := A.simpleLine (e j)
  let b := B.simpleLine (e j)
  let : Simple a := GradedVec.simple_line ℂ _
  let : Simple b := GradedVec.simple_line ℂ _
  have h : categoryTable ℂ (A.numbering e) = categoryTable ℂ (B.numbering e) := by
    funext x y z
    rw [A.categoryTable_numbering, B.categoryTable_numbering]
  exact (fusionFPDim_iso ℂ (SimpleClass.repOfIso a)).symm.trans <|
    (categoryTable_fpDim ℂ (A.numbering e) j).symm.trans <|
    (congrArg (fun t => FusionTable.fpDim t j) h).trans <|
    (categoryTable_fpDim ℂ (B.numbering e) j).trans (fusionFPDim_iso ℂ (SimpleClass.repOfIso b))

/-- For two pseudo-unitary solutions of the same fusion rules a
self-pairing on a fixed line has the same squared trace. -/
theorem loop_sq_eq (i : I) (p : ExactPairing (A.simpleLine i) (A.simpleLine i))
    (q : ExactPairing (B.simpleLine i) (B.simpleLine i)) :
    let := FusionCategory.ofExisting ℂ A.Space
    let := FusionCategory.ofExisting ℂ B.Space
    IsPseudoUnitary A.Space → IsPseudoUnitary B.Space →
      pairingTrace ℂ p p ^ 2 = pairingTrace ℂ q q ^ 2 := by
  let := FusionCategory.ofExisting ℂ A.Space
  let := FusionCategory.ofExisting ℂ B.Space
  let : Simple (A.simpleLine i) := GradedVec.simple_line ℂ _
  let : Simple (B.simpleLine i) := GradedVec.simple_line ℂ _
  intro _ _ h k
  exact (h.self_pairing_sq p).trans <|
    (congrArg (fun x : ℝ => (x : ℂ) ^ 2) (A.line_fpDim_eq B i)).trans (k.self_pairing_sq q).symm

end FusionMultiplicity.Rules.Recoupling
end CatLib
