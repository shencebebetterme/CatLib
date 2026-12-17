/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:32:42 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleModule
public import CatLib.Models.GradedVec.Twist.PointedCrossedModule

/-! # Invertible module classes and the pointed Picard parameters -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec TwistedGradedVec
  DualModuleCategory PointedPicard
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts braid finiteCharacters
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G] [IsAlgClosed k] [CharZero k]
  (a : cocycles G kˣ) (P : SubgroupDatum (assoc a))
local notation "T" => Vec a
local notation "M" => RightModules (Mon.X P.alg)
local notation "D" => DualModuleCategory T M k
local notation "J" => centerAction T M k ⋙ Center.forget D
local notation "L" => GradedVec.line k
local notation "I" => positiveInduction k T M
local notation "N" => FusionCenter.reverseBraided (A := T) ⋙ (J)
local instance (X : T) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

open SemisimpleModuleModel
open TwistedGradedVec.SubgroupDatum

/-- The two alpha-induction functors are tensor equivalences.
The negative one uses the inverse braiding on the same tensor category. -/
def BothInductions : Prop := (I).IsEquivalence ∧ (N).IsEquivalence

theorem bothInductions_iff : BothInductions a P ↔ Function.Bijective (modulePairing a P).flip := by
  rw [BothInductions,positive_equivalence_iff,negative_equivalence_iff,and_self]
  exact ⟨perfect_flip a P _, perfect_flip a P (modulePairing a P).flip⟩

def InvertibleClass (m : Classes k (Vec a)) : Prop :=
  ∃ R : SubgroupDatum (assoc a), Quotient.mk (moduleSetoid k (Vec a)) R.model = m ∧ BothInductions a R

theorem moduleBijection_model :
    moduleBijection a (Quotient.mk _ P.model) = modulePair a P := by
  change moduleBijection a (classification (assoc a) (Quotient.mk _ P)) = _
  unfold moduleBijection
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem invertibleClass_iff (m : Classes k (Vec a)) :
    InvertibleClass a m ↔ Function.Bijective (moduleBijection a m).β.flip := by
  constructor
  · rintro ⟨R,rfl,h⟩
    rw [moduleBijection_model]
    exact (bothInductions_iff a R).mp h
  · obtain ⟨⟨R⟩,rfl⟩ := (classification (assoc a)).surjective m
    intro t
    refine ⟨R,rfl,(bothInductions_iff a R).mpr ?_⟩
    change Function.Bijective (moduleBijection a (Quotient.mk _ R.model)).β.flip at t
    rw [moduleBijection_model] at t
    exact t

theorem invertibleClass_model :
    InvertibleClass a (Quotient.mk _ P.model) ↔ BothInductions a P := by
  rw [invertibleClass_iff,moduleBijection_model,bothInductions_iff]
  rfl

def perfectPairs (q : quadraticForms G kˣ) :
    {b : ModulePair q.val // Function.Bijective b.β.flip} ≃ Pair q where
  toFun b := ⟨b.val.B,MulEquiv.ofBijective _ b.property,b.val.diag⟩
  invFun p := ⟨⟨p.B,MonoidHom.flip (p.β.toMonoidHom : p.B →* p.B →* kˣ),by exact p.diag⟩,by exact p.β.bijective⟩
  left_inv b := rfl
  right_inv p := by
    cases p with | mk B f d =>
      have eq {i j : B ≃* (B →* kˣ)} (di : ∀ x, i x x = q.val x) (dj : ∀ x, j x x = q.val x)
          (e : i = j) : (Pair.mk (q := q) B i di) = ⟨B,j,dj⟩ := by subst j; rfl
      exact eq _ _ (MulEquiv.ext fun _ => rfl)

def picardParameters : {m : Classes k (Vec a) // InvertibleClass a m} ≃ Pair (form a) :=
  ((moduleBijection a).subtypeEquiv (invertibleClass_iff a)).trans (perfectPairs (form a))

/-- The pointed bijection in Theorem 4.3. -/
def picardStabilizer : {m : Classes k (Vec a) // InvertibleClass a m} ≃
    BraidedAutEquivClass.trivialOn k (Center.ofBraided (Vec a)) :=
  (picardParameters a).trans ((pairEquiv (form a)).trans (stabilizerEquiv a).toEquiv.symm)

def parameter (b : BothInductions a P) : Pair (form a) :=
  ⟨P.H,MulEquiv.ofBijective _ ((bothInductions_iff a P).mp b),modulePairing_diag a P⟩

theorem parameter_model (b : BothInductions a P) :
    picardParameters a ⟨Quotient.mk _ P.model,(invertibleClass_model a P).mpr b⟩ = parameter a P b := by
  unfold picardParameters
  rw [Equiv.trans_apply]
  refine congrArg (perfectPairs (form a)) (a₂ := ⟨modulePair a P,(bothInductions_iff a P).mp b⟩) ?_
  exact Subtype.ext (moduleBijection_model a P)

end CatLib.AbelianThreeCocycle
