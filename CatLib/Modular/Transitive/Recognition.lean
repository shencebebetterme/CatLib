/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:09:20 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleConjugate
public import CatLib.Modular.Transitive.EvenModel
public import CatLib.Modular.Transitive.AlcovePhase
public import CatLib.Modular.Transitive.Classification
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Prime transitive categories as conjugates of the even SU(2) model -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
open Tadpole ClosedSimpleClasses
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RibbonStructure C}
local notation "N" => ribbonTwistLevel r
local notation "Sub" => ClosedSimpleClasses ℂ C
set_option backward.isDefEq.respectTransparency false

def RibbonForm {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D) (σ : ℂ ≃ₐ[ℚ] ℂ) : Prop :=
  letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
  ∃ E : LinearBraidedEquivalence ℂ C D,
    ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z)

/-- A Galois conjugate of the even SU(2) category. The equivalence need
not come with a specified labelling of the source. -/
def EvenModel (r : RibbonStructure C) (k : ℕ) : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, RibbonForm r (evenRibbon k) σ

namespace EvenData
variable (M : EvenData r)
include M in
theorem odd : (N-2)%2 = 1 := by
  have big := M.large
  have n := M.prime.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at n
  omega

def alcove : Alcove ℂ ((N-2)/2) C where
  label := M.label
  zero := M.unit
  rule i j := (M.fusion i _ j).trans (even_top M.odd i j)

theorem ribbon :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (phase (N-2) ^ 2) = (M.char 2)^2 ∧
      ConjugateRibbon (evenRibbon (N-2)) σ.toRingEquiv M.alcove r (evenAlcove (N-2) M.odd) := by
  have big := M.large
  obtain ⟨σ,eq⟩ := phase_conjugate (k := N-2) (by omega) M.prime big M.char M.prim
  refine ⟨σ,eq,Alcove.conjugate _ _ _ _ _ (by omega) ?_ ?_⟩
  · intro i
    exact (M.dim i).trans ((phase_dimension eq i).symm.trans (congrArg σ (even_dim _ i).symm))
  · intro i
    exact (M.twist i).trans ((phase_twist eq i).symm.trans (congrArg σ (even_twist _ i).symm))

include M in
theorem model : EvenModel r (N-2) := by
  obtain ⟨σ,_,E,_,t⟩ := M.ribbon
  exact ⟨σ,E,t⟩

end EvenData

/-- Ng–Wang–Zhang, Theorem 6.4, existence with the intrinsic twist order. -/
theorem Action.ribbon_prime (h : Action r) (p : Prime (⊤ : Sub)) :
    Nat.Prime N ∧ 5 ≤ N ∧ EvenModel r (N-2) := by
  obtain ⟨M⟩ := h.even_data p
  exact ⟨M.prime,M.large,M.model⟩

end CatLib.Transitive
