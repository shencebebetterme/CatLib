/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:57:11 +08:00
-/
import CatLib.ModularFunctor.SphereBraids
import CatLib.ModularFunctor.TorusProbes
import CatLib.ModularFunctor.LoopConvention

/-! Regression tests for cutting, the nondegeneracy test and the weighted torus action. -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor CatLib.FusionCenter
open scoped Classical TensorProduct DirectSum MatrixGroups

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u + 1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)

local notation "H" => handleObject (C := C) k
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k

example (X Y : C) (f : 𝟙_ C ⟶ X ⊗ Y) :
    sewSeparating k Y X (channelMove k (β_ X Y) ((sewSeparating k X Y).symm f)) =
      f ≫ (β_ X Y).hom := by
  rw [sew_channelMove, LinearEquiv.apply_symm_apply]

example (A : (V) ≃ₗ[k] (V))
    (h : ∀ i, A (handleLongitude k i (handleVacuum k)) =
      A (handleVacuum k) ≫ handleEncircling k r i) :
    IsIso (pairingTranspose (handlePairing (C := C) k)) := by
  apply (isModular_iff_handlePairing k r).mp
  apply isModular_of_handleExchange k r A.toLinearMap A.injective
  intro i
  rw [← handleLongitude_vacuum]
  exact h i

example (hm : r.IsModular k) :
    ∃ δ : kˣ, (δ : k) ^ 2 = (∑ i, ribbonSimpleDimensionOver k r i ^ 2) ∧
      ∃ ρ : TorusMaslov.Weighted →* ((V) ≃ₗ[k] (V)),
        ρ ⟨ModularGroup.S, 1⟩ = onBlock k (𝟙_ C) H (exchangeHandle k r hm δ) ∧
        ρ ⟨ModularGroup.T, 1⟩ = onBlock k (𝟙_ C) H (handleMeridian k r) ∧
        ρ (TorusMaslov.extension.inl (.ofAdd 1)) =
          LinearEquiv.smulOfUnit (surgeryAnomaly k r hm δ) := by
  obtain ⟨δ, hδ, -⟩ := exists_linkedExchange k r hm
  obtain ⟨ρ, hs, ht, hw⟩ := closedExchange_weighted k r hm δ hδ
  refine ⟨δ, hδ, ρ, hs.trans ?_, ht, ?_⟩
  · exact LinearEquiv.ext fun x => (onBlock_exchangeHandle k r hm δ _ x).symm
  · simpa only [zpow_one] using hw 1

example : TorusMaslov.index (ModularGroup.S * ModularGroup.T)
    (ModularGroup.S * ModularGroup.T) = 1 := by decide

#print axioms CatLib.ModularFunctor.channelMove_pentagon
#print axioms CatLib.ModularFunctor.channelMove_hexagon
#print axioms CatLib.ModularFunctor.channelMove_twist
#print axioms CatLib.ModularFunctor.cutHandle_commute
#print axioms CatLib.ModularFunctor.isModular_iff_handleExchange
#print axioms CatLib.ModularFunctor.exists_linkedExchange
#print axioms CatLib.ModularFunctor.closedExchange_inverse
#print axioms CatLib.ModularFunctor.closedExchange_representation
#print axioms CatLib.ModularFunctor.closedExchange_weighted

attribute [local instance] CatLib.InternalHochschild.Words.tupleCategory

example (g n : ℕ) {x y : CatLib.DavydovYetter.Multilinear.Word C n} (a : x ⟶ y)
    (hm : r.IsModular k) (δ : kˣ) :
    let s := boundaryMove k g n (exchangeHandle k r hm δ)
    let F := boundaryBlock k C (g+1) n
    F.map a ≫ s.hom.app y = s.hom.app x ≫ F.map a :=
  (boundaryMove k g n (exchangeHandle k r hm δ)).hom.naturality a

#print axioms CatLib.ModularFunctor.boundaryBlock_multilinear
#print axioms CatLib.ModularFunctor.boundaryCut
#print axioms CatLib.ModularFunctor.boundarySew
#print axioms CatLib.ModularFunctor.boundaryOpen_exchange

example : IsIso (pairingTranspose (handlePairing (C := C) k)) ↔ HasTorusProbes k r :=
  (isModular_iff_handlePairing k r).symm.trans (isModular_iff_torusProbes k r)

#print axioms CatLib.ModularFunctor.isModular_iff_torusProbes

open scoped CategoryTheory.Prod

example {I : Type*} (c : I → C) (a : StringDiagram.Boundary I) (x : 𝟙_ C ⟶ a.obj c) :
    (framedSphere r.toBraidingTwist k I).map
      (circleTurns c (fun _ => 1) ×ₘ outerTwist a) x = x :=
  framedSphere_outerTwist r.toBraidingTwist k c a x

#print axioms CatLib.ModularFunctor.framedSphere_path
#print axioms CatLib.ModularFunctor.framedSphere_turn
#print axioms CatLib.ModularFunctor.framedSphere_sew
#print axioms CatLib.ModularFunctor.framedSphere_outerTwist

#print axioms CatLib.ModularFunctor.sphereNormalization

-- The outgoing coefficient uses the chosen label, with the old boundary fixed.
example (hm : r.IsModular k) (δ : kˣ) (X : C) (i j : SimpleClass C)
    (x : 𝟙_ C ⟶ X ⊗ (i.rep ⊗ ((i.repᘁ : C) ⊗ 𝟙_ C))) :
    wordS k r hm δ X (DirectSum.lof k _ (fun a : SimpleClass C => loopWordSpace k X a.rep) i x) j =
      (ribbonSimpleDimensionOver k r j / (δ : k)) •
        (x ≫ X ◁ (i.rep ◁ (ρ_ (i.repᘁ : C)).hom ≫
          loopArc (r.θ.hom.app i.rep) (ε_ i.rep (i.repᘁ)) (η_ j.rep (j.repᘁ)) ≫
          j.rep ◁ (ρ_ (j.repᘁ : C)).inv)) :=
  by rw [wordS_single]
     rfl

#print axioms CatLib.ModularFunctor.loopBend_pairing
#print axioms CatLib.ModularFunctor.punctureS_apply
#print axioms CatLib.ModularFunctor.wordS_single
#print axioms CatLib.ModularFunctor.wordS_natural
#print axioms CatLib.ModularFunctor.exists_wordS
