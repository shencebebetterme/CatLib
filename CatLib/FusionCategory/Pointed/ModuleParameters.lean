/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:58:59 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleConjugacy
public import CatLib.FusionCategory.Finiteness.ModuleCategories

/-! # Classification of indecomposable module categories over twisted graded spaces -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open MonoidalLeftAction Subgroup ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω}
local notation "T" => TwistedGradedVec ω hω
local notation "L" => homogeneousLine ω hω
open SemisimpleModuleModel
variable [IsAlgClosed k] [CharZero k]
namespace SubgroupDatum
variable (P Q : SubgroupDatum hω)
local notation "A" => P.alg
local notation "B" => Q.alg
local notation "R" => RightModules.regular (Mon.X P.alg)
local notation "S" => RightModules.regular (Mon.X Q.alg)
local notation "M" => RightModules (Mon.X P.alg)
local notation "N" => RightModules (Mon.X Q.alg)

/-- The transitive module category for the pair (H,ψ). -/
def model : SemisimpleModuleModel.{u+1} k T := by
  let := P.regular_simple
  let := RightModules.linearModuleCategory k (A).X
  have h := semisimple_indecomposable hω P.H P.ψ P.law
  exact ⟨M,h.1,⟨SimpleClass.of R⟩,h.2⟩

variable (hω) in
def conjugacy : Setoid (SubgroupDatum hω) where
  r := Conjugate
  iseqv := by
    constructor
    · intro X
      exact (X.equivalent_iff X).mp ⟨ModuleEquivalence.refl _ _⟩
    · intro X Y h
      exact (Y.equivalent_iff X).mp ⟨((X.equivalent_iff Y).mpr h).some.inverse⟩
    · intro X Y Z h t
      exact (X.equivalent_iff Z).mp ⟨((X.equivalent_iff Y).mpr h).some.trans
        ((Y.equivalent_iff Z).mpr t).some⟩

omit [CharZero k] in
theorem exists_model (X : SemisimpleModuleModel.{u+1} k T) :
    ∃ D : SubgroupDatum hω, Nonempty (ModuleEquivalence T X.carrier D.model.carrier) := by
  let := simpleAction ω hω X.carrier
  let i := X.nonzero.some
  obtain ⟨ψ,hψ,e⟩ := exists_twistedSubgroupModuleEquivalence ω hω i X.semisimple X.indecomposable
  exact ⟨⟨MulAction.stabilizer G i,ψ,hψ⟩,e⟩

variable (hω) in
/-- Ostrik's pointed parameter space, with the twisting built into the
conjugation relation and an actual module category assigned to every pair. -/
def classification : Quotient (conjugacy hω) ≃ Quotient (moduleSetoid.{u+1} k T) := by
  let f : Quotient (conjugacy hω) → Quotient (moduleSetoid.{u+1} k T) :=
    Quotient.map model fun X Y h => (X.equivalent_iff Y).mpr h
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ X Y => exact fun e => Quotient.sound ((X.equivalent_iff Y).mp
        (Quotient.exact (s := moduleSetoid.{u+1} k T) e))
  intro x
  induction x using Quotient.inductionOn with
  | _ X =>
    obtain ⟨D,e⟩ := exists_model X
    exact ⟨Quotient.mk _ D,(Quotient.sound (s := moduleSetoid.{u+1} k T) e).symm⟩

theorem classification_mk :
    classification hω (Quotient.mk _ P) = Quotient.mk _ P.model := rfl

end SubgroupDatum
end CatLib.TwistedGradedVec
