/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:33:20 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingChannels
public import CatLib.TensorCategory.Ribbon.ClosedCrossing
import CatLib.FusionCategory.FusionMultiplicity.VacuumTrace

/-! # The closed crossing in a recoupling model

The right dual pairing chosen from the vacuum entry gives a cup scaled
by its inverse. Crossing into the unique reversed slot then gives the
ratio of the vacuum R and F entries for any choice of representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
open CategoryTheory MonoidalCategory FusionChannels
set_option backward.isDefEq.respectTransparency false

/-- The cup on a pair of lines is a scalar multiple of the corresponding
trivalent vertex. -/
theorem pairCup_eq_slotVertex (N : Rules I M) (a d : I) (s : k) :
    N.pairCup a d s = s • N.slotVertex k a d N.unit N.unitSlot := by
  apply from_line_ext
  change component _ N.unit N.unitGenerator = _
  rw [pairCup_generator, component_smul_apply, slotVertex_generator]

/-- Contracting the unit vertex in an admissible vacuum slot gives the identity. -/
theorem slotVertex_pairCap (N : Rules I M) (a d : I) (h : N.allows a d N.unit N.unitSlot) :
    N.slotVertex k a d N.unit N.unitSlot ≫ N.pairCap a d = 𝟙 _ := by
  simpa only [pairCup_eq_slotVertex, one_smul] using N.pairCup_comp_pairCap a d (1 : k) h

namespace RigidForm
variable (P : N.RigidForm k)

/-- The scalar of a closed crossing is the vacuum R entry divided by
the vacuum F entry. The pairing on the given representative is arbitrary. -/
theorem crossingClosure_eq {b : BraidedCategory P.Space}
    {R : ∀ a b c, Matrix (N.Slot a b c) (N.Slot b a c) k}
    (h : P.data.HasBraidingMatrices b R) (a : I)
    {X Y : P.Space} [ExactPairing X Y] (i : X ≅ P.data.simpleLine a) :
    crossingClosure X Y = (R a (P.dual a) N.unit (P.cupSlot a) (P.capSlot a) /
      P.data.F a (P.dual a) a a N.vacuum N.vacuum) • 𝟙 (𝟙_ P.Space) := by
  let := P.data.exactPairingOfVacuum a (P.dual a) (P.uniqueVac a) (P.invertible a).ne_zero
    (P.snake a)
  rw [crossingClosure_congr (Y' := P.data.simpleLine (P.dual a)) i]
  let s := (P.data.F a (P.dual a) a a N.vacuum N.vacuum)⁻¹
  let v : P.data.simpleLine (P.dual a) ⊗ P.data.simpleLine a ⟶ 𝟙_ P.Space :=
    N.pairCap (P.dual a) a
  have cap : P.data.slotVertex (P.dual a) a N.unit (P.capSlot a) ≫ v = 𝟙 (𝟙_ P.Space) :=
    N.slotVertex_pairCap (P.dual a) a (P.capSlot a).property
  change (N.pairCup a (P.dual a) s : 𝟙_ P.Space ⟶
    P.data.simpleLine a ⊗ P.data.simpleLine (P.dual a)) ≫
    (β_ (P.data.simpleLine a) (P.data.simpleLine (P.dual a))).hom ≫ v = _
  rw [pairCup_eq_slotVertex]
  change (s • P.data.slotVertex a (P.dual a) N.unit (P.cupSlot a)) ≫ _ = _
  rw [Linear.smul_comp, ← Category.assoc, h a (P.dual a) N.unit (P.cupSlot a),
    Finset.sum_eq_single (P.capSlot a)]
  · rw [Linear.smul_comp, cap, smul_smul, mul_comm, div_eq_mul_inv]
  · exact fun j _ hj => False.elim (hj (P.capSlot_eq a j))
  · simp

/-- The specified dimensions agree with the twisted closed crossings
exactly when the division-free vacuum equations hold. -/
theorem closure_iff (b : BraidedCategory P.Space) (B : BraidingSymbols P.data)
    (h : P.data.HasBraidingMatrices b B.R) (θ : I → kˣ) (d : I → k) :
    letI := P.rigid
    let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
    (∀ i, (θ i : k) • crossingClosure (e i).rep (HasRightDual.rightDual (e i).rep) = d i • 𝟙 (𝟙_ P.Space)) ↔
      P.HasDimensions B θ d := by
  let := P.rigid
  intro e
  let : Simple (𝟙_ P.Space) := GradedVec.simple_line k N.unit
  refine forall_congr' fun i => ?_
  let u : (e i).rep ≅ P.data.simpleLine i := SimpleClass.repOfIso (GradedVec.line k i)
  rw [P.crossingClosure_eq h i u, smul_smul, ← mul_div_assoc,
    (smul_left_injective k (id_nonzero (𝟙_ P.Space))).eq_iff, div_eq_iff (P.invertible i).ne_zero]

end RigidForm
end CatLib.FusionMultiplicity.Rules
