/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:16:56 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Orbit
public import CatLib.Models.IzumiXu.Unitary
public import CatLib.FusionCategory.FusionMultiplicity.ConjugateHilbert
public import CatLib.FusionCategory.FusionMultiplicity.PseudoUnitary
public import CatLib.Classification.UnitaryModels

/-! # Unitary representatives in each Izumi–Xu Galois orbit

Both phases have explicit unitary recoupling presentations at the
positive loop. A pseudo-unitary conjugate must keep the loop fixed, since
its square is intrinsic and the two roots have nonzero sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory FusionMultiplicity FusionTable TensorCategory FusionCenter
open GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable (s : Branch)

/-- Both choices of phase give actual graded Hilbert models. -/
def unitaryModel (b : Bool) : UnitaryModel (Space s (Hilbert.conjugation b)) :=
  Hilbert.ofConjugateRecoupling (recoupling s) (adjoint s) b

def unitaryRealization (b : Bool) : UnitaryRealization.{1,0} (row s).table_laws :=
  (row s).table_laws.unitaryRealization
    (realization s (Hilbert.conjugation b)).identification (unitaryModel s b)

theorem parameter_conjugation (b : Bool) :
    parameter s (Hilbert.conjugation b) = (choices s (b,false)).val := by
  change parameter s (Hilbert.conjugation b) = pair s (b,false)
  cases b
  · rfl
  · exact Prod.ext star_omega (show star (d s) = d s from by simp [d])

variable (σ : ℂ ≃+* ℂ)

theorem fixed_loop (pu : IsPseudoUnitary (Space s σ)) : σ (d s) = d s := by
  have sq : σ (d s) ^ 2 = d s ^ 2 := by
    let τ := Hilbert.conjugation false
    have h := (coefficients s σ).loop_sq_eq (coefficients s τ) 3
      (pairing s σ) (pairing s τ) pu (unitaryModel s false).pseudoUnitary
    exact (congrArg (· ^ 2) (loop s σ).symm).trans <|
      h.trans (congrArg (· ^ 2) (loop s τ))
  have e : σ (d s) ^ 2 = s.mult * σ (d s) + 3 := (allowed s σ).2
  apply mul_left_cancel₀ (show (s.mult : ℂ) ≠ 0 by cases s <;> norm_num [Branch.mult])
  linear_combination sq - e + d_sq s

theorem realization_equiv (b : Bool) : IsTensorEquivalent ℂ (unitaryRealization s b).C
    (Space s (automorphism s (b,false))) :=
  (unitaryModel s b).tensorEquivalent.trans
    (tensor_iff.mpr ((parameter_conjugation s b).trans (parameter_choice s _).symm))

theorem unitaryRealization_iff (b c : Bool) :
    IsTensorEquivalent ℂ (unitaryRealization s b).C (unitaryRealization s c).C ↔ b = c := by
  constructor
  · intro e
    exact congrArg Prod.fst ((chosen_iff s _ _).mp ((realization_equiv s b).symm.trans
      (e.trans (realization_equiv s c))))
  · rintro rfl
    exact (realization_equiv s b).trans (realization_equiv s b).symm

/-- A fixed positive loop forces and determines one of the two unitary
equivalence classes, indexed by the two phases. -/
theorem fixed_loop_iff : σ (d s) = d s ↔
    ∃! b, IsTensorEquivalent ℂ (unitaryRealization s b).C (Space s σ) := by
  refine UnitaryRealization.recognition_iff (unitaryRealization s)
    (fixed_loop s σ) (unitaryRealization_iff s) ?_
  intro h
  obtain ⟨b,hb⟩ : ∃ b, parameter s (Hilbert.conjugation b) = parameter s σ := by
    rcases (phases _).mp (allowed s σ).1 with e|e
    · exact ⟨false,Prod.ext e.symm h.symm⟩
    exact ⟨true,(parameter_conjugation s true).trans (Prod.ext e.symm h.symm)⟩
  exact ⟨b,(unitaryModel s b).tensorEquivalent.trans (tensor_iff.mpr hb)⟩

theorem unitary_iff : Nonempty (UnitaryModel (Space s σ)) ↔ σ (d s) = d s :=
  UnitaryRealization.unitary_iff (unitaryRealization s) (fixed_loop s σ) (fixed_loop_iff s σ)

theorem unitaryModel_iff :
    Nonempty (UnitaryModel (Space s σ)) ↔ IsPseudoUnitary (Space s σ) :=
  UnitaryModel.iff_of_pseudoUnitary ((unitary_iff s σ).mpr ∘ fixed_loop s σ)

theorem pseudoUnitary_iff : IsPseudoUnitary (Space s σ) ↔ σ (d s) = d s :=
  (unitaryModel_iff s σ).symm.trans (unitary_iff s σ)

/-- For the original four tensor labels, the loop bit must be false
while the phase bit can be chosen freely. -/
theorem chosen_unitary_iff (b : Bool × Bool) :
    Nonempty (UnitaryModel (Space s (automorphism s b))) ↔ b.2 = false := by
  rw [unitary_iff]
  have h := congrArg Prod.snd (parameter_choice s b)
  change automorphism s b (d s) = (pair s b).2 at h
  rw [h]
  cases b with
  | mk a b => cases b <;> simp [pair,Ne.symm (d_ne s)]

end CatLib.IzumiXu.Galois
