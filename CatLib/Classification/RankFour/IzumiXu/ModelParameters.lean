/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:45:07 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.NormalForm
public import CatLib.Models.IzumiXu.Galois.Detection
public import CatLib.FusionCategory.FusionMultiplicity.Equivalences
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Matching an abstract solution with an actual Galois model -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open TensorCategory FusionCenter

theorem inverse_vacuum (σ : ℂ ≃+* ℂ) :
    ((shape s).cross (Galois.coefficients s σ) 0 0)⁻¹ = σ (Galois.d s) := by
  have e : pairingTrace ℂ (Galois.pairing s σ) (Galois.pairing s σ) =
      ((shape s).cross (Galois.coefficients s σ) 0 0)⁻¹ :=
    (pairingTrace_eq_iff _ _ _ _).mpr
      ((Galois.coefficients s σ).vacuum_loop 3 (vacuum_unique s 3)
        (Galois.vacuum_ne s σ 3) (Galois.vacuum_eq s σ 3))
  exact e.symm.trans (Galois.loop s σ)

variable {D : Type} (coord : Group × D ≃ Slots s)

/-- The two obligations for each multiplicity. -/
structure Complete : Prop where
  sign {R : Solution s} {ε : ℂ} (h : Standard s coord R ε) : ε = 1
  equivalent {R T : Solution s} {ε δ : ℂ} (h : Standard s coord R ε)
      (g : Standard s coord T δ)
      (vac : (shape s).cross R 0 0 = (shape s).cross T 0 0)
      (pair : (shape s).gXg R 1 1 = (shape s).gXg T 1 1) :
      IsTensorEquivalent ℂ R.Space T.Space

variable {s coord} (c : Complete s coord)
include c

theorem Complete.choose_model {R : Solution s} {ε : ℂ} (h : Standard s coord R ε) :
    ∃ σ : ℂ ≃+* ℂ, (shape s).cross R 0 0 = (shape s).cross (Galois.coefficients s σ) 0 0 ∧
      (shape s).gXg R 1 1 = (shape s).gXg (Galois.coefficients s σ) 1 1 := by
  let z := (shape s).gXg R 1 1
  let v := (shape s).cross R 0 0
  have allowed : Galois.Allowed s (z,v⁻¹) := by
    refine ⟨h.cubic,?_⟩
    have m := h.mass
    simp only [Group,Slots,Fintype.card_fin,Nat.cast_ofNat,c.sign h,one_mul] at m
    change v⁻¹ ^ 2 = (s.mult:ℂ) * v⁻¹ + 3
    have ne : v ≠ 0 := h.vac
    field_simp
    unfold v
    linear_combination -m
  obtain ⟨σ,t⟩ := Galois.exists_parameter s (z,v⁻¹) allowed
  refine ⟨σ,?_,?_⟩
  · apply inv_injective
    rw [inverse_vacuum]
    exact congrArg Prod.snd t.symm
  · rw [Galois.mixed s σ 1 (by decide)]
    exact congrArg Prod.fst t.symm

theorem Complete.recoupling [Fintype D] (R : Solution s) [RigidCategory R.Space] :
    ∃ σ : ℂ ≃+* ℂ, IsTensorEquivalent ℂ R.Space (Galois.Space s σ) := by
  obtain ⟨U,ε,h,_,_⟩ := exists_standard s coord R
  obtain ⟨σ,v,b⟩ := c.choose_model h
  let : RigidCategory (Galois.coefficients s σ).Space :=
    inferInstanceAs (RigidCategory (Galois.Space s σ))
  obtain ⟨V,δ,g,α,β⟩ := exists_standard s coord (Galois.coefficients s σ)
  refine ⟨σ,(R.change_basis U).trans ((c.equivalent h g ?_ ?_).trans
    ((Galois.coefficients s σ).change_basis V).symm)⟩
  · exact v.trans β.symm
  · rwa [α]

end CatLib.IzumiXu.Classification
