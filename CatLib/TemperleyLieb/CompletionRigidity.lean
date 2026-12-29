/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:03:12 +08:00
-/
module

public import CatLib.TemperleyLieb.AdditiveCompletion
public import CatLib.TemperleyLieb.StrandPairing
public import CatLib.CategoryTheory.Monoidal.KaroubiInclusion
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing
public import CatLib.Models.SlTwo.PieriRigidity

/-! # Fusion structure on the additive Temperley–Lieb completion

The elementary cup and cap descend to the matrix category with their
original positive loop value. The Jones–Wenzl generators have the alcove
Pieri rule, so duals of the strand suffice for rigidity of the completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory SlTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (ℓ : ℕ)
local notation "δ" => loopValue ℓ
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "Q" => Quotient.functor (karoubiNegligibleRel ℂ δ)
local notation "J" => Mat_.embedding (C)
local notation "W" => SchurGenerators.matrices (jwGenerators ℓ)

/-- The singleton matrix on the image of one strand. -/
abbrev completionStrand : Completion ℓ := (J).obj ((Q).obj (jwKaroubi ℂ δ 1))

/-- Push the given diagrammatic pairing through all three monoidal functors. -/
def completionPairingWithLoop :
    {p : ExactPairing (completionStrand ℓ) (completionStrand ℓ) //
      p.coevaluation' ≫ p.evaluation' = δ • 𝟙 (𝟙_ (Completion ℓ))} := by
  unfold completionStrand
  rw [jwKaroubi_one]
  let F := Idempotents.toKaroubi (TLCat ℂ δ) ⋙ (Q) ⋙ (J)
  letI := strandPairing ℂ δ
  exact ⟨mapExactPairing F (TLCat.obj ℂ δ 1) (TLCat.obj ℂ δ 1),
    SelfPairing.map_loop F (strandPairing ℂ δ) δ (strandPairing_loop ℂ δ)⟩

/-- The pairing inherited from the cup and cap of the original diagram category. -/
@[instance_reducible] def completionPairing :
    ExactPairing (completionStrand ℓ) (completionStrand ℓ) :=
  (completionPairingWithLoop ℓ).val

theorem completionPairing_loop :
    (completionPairing ℓ).coevaluation' ≫ (completionPairing ℓ).evaluation' =
      δ • 𝟙 (𝟙_ (Completion ℓ)) :=
  (completionPairingWithLoop ℓ).property

variable {ℓ}

/-- Full faithfulness of the matrix embedding preserves all Jones–Wenzl multiplicities. -/
theorem completion_multiplicity (pos : 0 < ℓ) (a b c : Weight ℓ) :
    Module.finrank ℂ ((W).obj c ⟶ (W).obj a ⊗ (W).obj b) = fusion ℓ a b c := by
  let Z := (jwGenerators ℓ).obj a ⊗ (jwGenerators ℓ).obj b
  let e : ((jwGenerators ℓ).obj c ⟶ Z) ≃ₗ[ℂ] ((J).obj ((jwGenerators ℓ).obj c) ⟶ (J).obj Z) :=
    LinearEquiv.ofBijective ((J).mapLinearMap ℂ)
      (Functor.FullyFaithful.ofFullyFaithful (J)).homEquiv.bijective
  let t := Functor.Monoidal.μIso (J) ((jwGenerators ℓ).obj a) ((jwGenerators ℓ).obj b)
  exact ((e.trans (Linear.homCongr ℂ (Iso.refl _) t.symm)).finrank_eq).symm.trans
    (tensor_finrank ℓ pos a b c)

/-- Tensoring with the strand moves one step along the alcove. -/
theorem completionPieri (pos : 0 < ℓ) : Pieri (W) (completionStrand ℓ) pos where
  zero := ⟨(J).mapIso (vacuum ℓ) ≪≫ (Functor.Monoidal.εIso (J)).symm⟩
  one := ⟨Iso.refl _⟩
  step c b := by
    refine (completion_multiplicity pos b ⟨1,by omega⟩ c).trans ?_
    rw [fusion_one_right pos]
    exact if_congr (by omega) rfl rfl

/-- The existing juxtaposition tensor product is fusion at every positive level. -/
@[instance_reducible] def completionFusionCategory (pos : 0 < ℓ) :
    FusionCategory ℂ (Completion ℓ) := by
  letI := completionPairing ℓ
  letI : HasRightDual (completionStrand ℓ) := ⟨completionStrand ℓ⟩
  letI : HasLeftDual (completionStrand ℓ) := ⟨completionStrand ℓ⟩
  exact (completionPieri pos).fusionCategory

end CatLib.TemperleyLieb
