/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:51:19 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BasedParameters
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The orbit count for indecomposable pointed module categories -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory GradedVec.SubgroupAlgebra SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P Q : SubgroupDatum h)
local notation "T" => TwistedGradedVec ω h

instance : SMul G (Based h) :=
  ⟨fun x => Quotient.map (fun D => D.translated x) (fun D E => D.translate_iso E x)⟩

theorem smul_base (x : G) : x • P.base = (P.translated x).base := rfl

variable [IsAlgClosed k] [CharZero k]

theorem conjugate_iff_smul : P.Conjugate Q ↔ ∃ x : G, x • Q.base = P.base := by
  rw [← equivalent_iff,equivalent_iff_conjugate_algebra]
  exact exists_congr fun x => by rw [smul_base,eq_comm,base_eq_iff]

instance : MulAction G (Based h) where
  one_smul b := by
    induction b using Quotient.inductionOn with
    | _ D =>
      obtain ⟨x,w⟩ := (D.conjugate_iff_smul D).mp
        ((D.equivalent_iff D).mp ⟨ModuleEquivalence.refl _ _⟩)
      change (1:G) • D.base = D.base
      nth_rw 1 [← w]
      rw [smul_base,smul_base,← translate_mul,one_mul]
      exact w
  mul_smul x y b := by
    induction b using Quotient.inductionOn with
    | _ D => exact D.translate_mul x y

def orbits (h : IsAssociatorCocycle ω) :
    Quotient (conjugacy h) ≃ MulAction.orbitRel.Quotient G (Based h) := by
  have test (R S : SubgroupDatum h) : R.Conjugate S ↔
      MulAction.orbitRel G (Based h) R.base S.base := R.conjugate_iff_smul S
  apply Equiv.ofBijective (Quotient.map base (fun R S => (test R S).mp))
  constructor
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ R S => exact fun e => Quotient.sound ((test R S).mpr
        (Quotient.exact (s := MulAction.orbitRel G (Based h)) e))
  · intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      induction y using Quotient.inductionOn with
      | _ R => exact ⟨Quotient.mk _ R,rfl⟩

def moduleOrbits (h : IsAssociatorCocycle ω) :
    Classes k (TwistedGradedVec ω h) ≃ MulAction.orbitRel.Quotient G (Based h) :=
  (classification h).symm.trans (orbits h)

instance finiteBased : Finite (Based h) := by
  let := finite_classes.{u+1} k (T)
  let := Finite.of_equiv _ (moduleOrbits h)
  exact Finite.of_finite_mulAction_orbitRel_quotient G _

theorem count_modules (h : IsAssociatorCocycle ω) [Fintype G] :
    Nat.card (Classes k (TwistedGradedVec ω h)) * Nat.card G =
      ∑ x : G, Nat.card (MulAction.fixedBy (Based h) x) := by
  let := Fintype.ofFinite (Based h)
  rw [Nat.card_congr (moduleOrbits h)]
  simp only [Nat.card_eq_fintype_card, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]

end CatLib.TwistedGradedVec.SubgroupDatum
