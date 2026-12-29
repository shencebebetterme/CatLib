/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:03:47 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Detection
public import CatLib.Models.IzumiXu.Galois.Parameters
public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # Four pairwise inequivalent tensor categories on each Izumi–Xu row

Independent conjugation of the mixed phase and of the exceptional loop
gives an explicit injection into the unmarked tensor classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (s : Branch)

def pair (b : Bool × Bool) : ℂ × ℂ :=
  (if b.1 then -1 - omega else omega,if b.2 then s.mult - d s else d s)

theorem pair_allowed (b : Bool × Bool) : Allowed s (pair s b) := by
  constructor
  · rw [phases]
    unfold pair
    dsimp only
    split <;> simp
  · rw [dimensions]
    unfold pair
    dsimp only
    split <;> simp

def choices : Bool × Bool ≃ {p : ℂ × ℂ // Allowed s p} := by
  refine Equiv.ofBijective (fun b => ⟨pair s b,pair_allowed s b⟩) ⟨?_,?_⟩
  · rintro ⟨u,v⟩ ⟨x,y⟩ h
    have eq := congrArg Subtype.val h
    cases u <;> cases x <;> cases v <;> cases y <;>
      simp [pair,omega_ne,Ne.symm omega_ne,d_ne,Ne.symm (d_ne s)] at eq ⊢
  · rintro ⟨⟨z,w⟩,h⟩
    rcases (phases _).mp h.1 with a|a <;> rcases (dimensions s _).mp h.2 with b|b
    · exact ⟨(false,false),Subtype.ext (Prod.ext a.symm b.symm)⟩
    · exact ⟨(false,true),Subtype.ext (Prod.ext a.symm b.symm)⟩
    · exact ⟨(true,false),Subtype.ext (Prod.ext a.symm b.symm)⟩
    · exact ⟨(true,true),Subtype.ext (Prod.ext a.symm b.symm)⟩

def automorphism (b : Bool × Bool) : ℂ ≃+* ℂ :=
  (exists_parameter s _ (choices s b).property).choose

theorem parameter_choice (b : Bool × Bool) :
    parameter s (automorphism s b) = (choices s b).val :=
  (exists_parameter s _ (choices s b).property).choose_spec

theorem chosen_iff (b c : Bool × Bool) :
    IsTensorEquivalent ℂ (Space s (automorphism s b)) (Space s (automorphism s c)) ↔ b = c := by
  constructor
  · intro h
    have p := necessary h
    exact (choices s).injective (Subtype.ext ((parameter_choice s b).symm.trans
      ((show parameter s (automorphism s b) = parameter s (automorphism s c)
        from Prod.ext p.1 p.2).trans (parameter_choice s c))))
  · rintro rfl
    exact ⟨𝟭 _,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

abbrev tensorRel := Realization.tensorSetoid.{1,0} ℂ (row s).table_laws

def four : Bool × Bool ↪ Quotient (tensorRel s) where
  toFun b := Quotient.mk _ (realization s (automorphism s b))
  inj' := fun b c h => (chosen_iff s b c).mp
    ((Realization.tensorSetoid_iff _ _).mp (Quotient.exact h))

theorem four_le [Finite (Quotient (tensorRel s))] : 4 ≤ Nat.card (Quotient (tensorRel s)) := by
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective (four s) (four s).injective

end CatLib.IzumiXu.Galois
