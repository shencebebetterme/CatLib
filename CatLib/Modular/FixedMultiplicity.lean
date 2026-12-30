/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:47:47 +08:00
-/
module

public import CatLib.Modular.RecouplingRecognition
public import CatLib.FusionCategory.Deformation.ModularAlgebra

/-! # Realizing matrices with prescribed channel multiplicities

The input is a set of slot rules, a matrix and twist units. We do not
assume that the multiplication is associative or admits a realization.
Balancing and the label duality condition can be checked before forming
the ideal. In this fixed-multiplicity test the matrix can be singular.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionCenter
universe z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] (N : Rules I M) (S : Matrix I I k) (θ : I → kˣ)

/-- One ribbon fusion category realizes the given integer multiplicities,
unnormalized Hopf links and twists in the same labelling. -/
def RealizesMatrices : Prop :=
  ∃ (C : Type (z+1)) (_ : Category.{z} C) (_ : BraidedFusionCategory k C)
    (e : I ≃ SimpleClass C) (r : RibbonStructure C),
    (∀ i j l, fusionMultiplicity k (e i).rep (e j).rep (e l).rep =
      Fintype.card (N.Slot i j l)) ∧ e N.unit = fusionUnitClass k ∧
    (∀ i j, r.sMatrix k (e i) (e j) = S i j) ∧
    ∀ i, twistScalar k r (e i) = (θ i : k)

variable [IsAlgClosed k] (dual : I → I) (inv : Function.Involutive dual)
  (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))

include inv vac in
/-- The numerical test contains no quantifier over categories or functors. -/
theorem realizesMatrices_iff_symbols :
    N.RealizesMatrices S θ ↔
      (∀ i, θ (dual i) = θ i) ∧ N.Balances S θ ∧ N.HasRibbonSymbols dual θ (S N.unit) := by
  constructor
  · rintro ⟨C,c,b,e,r,hm,hu,hs,ht⟩
    exact N.symbols_of_matrices (RibbonMatrixConditions.of_entries r hu hs ht) hm dual inv vac
  · rintro ⟨hd,bal,P,hp,B,mon,dim⟩
    let := P.fusion
    let := P.data.braidingEquiv.symm B
    let := BraidedFusionCategory.ofExisting k P.Space
    have h := P.matrices B (by rw [hp]; exact hd) bal mon dim
    exact ⟨P.Space,inferInstance,inferInstance,GradedVec.simpleClassEquiv k,h.ribbon,
      P.data.categoryRule_simpleClassEquiv,h.unit,h.entries,h.twist⟩

/-- For fixed slot counts the remaining test is properness of one
finitely generated ideal in the entries of the four symbol matrices. -/
theorem realizesMatrices_iff_proper :
    N.RealizesMatrices S θ ↔ (∀ i, θ (dual i) = θ i) ∧ N.Balances S θ ∧
      N.modularIdeal dual inv vac θ (S N.unit) ≠ ⊤ :=
  (N.realizesMatrices_iff_symbols S θ dual inv vac).trans
    (and_congr_right' (and_congr_right' (N.modularIdeal_ne_top_iff dual inv vac θ _).symm))

end CatLib.FusionMultiplicity.Rules
