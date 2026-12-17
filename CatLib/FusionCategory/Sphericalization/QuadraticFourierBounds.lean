/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:44:03 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.ConductorEstimates
public import Mathlib.Logic.Equiv.Bool

/-! # The two-conjugate case of the signed conductor bounds -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]
local notation "K" => signedDimensionField sd

/-- For a dimension-field orbit of size two, the Fourier weights are
differences of reciprocal codegrees. Arbitrary families of distinct
ordinary and signed characters may be included in the two sums. -/
theorem reciprocal_codegree_difference_bounds {N : ℕ} [NeZero N]
    (Q : CenterCongruenceAction sd N) (τ : ℂ ≃+* ℂ) (ξ : DirichletCharacter ℂ N)
    (nontrivial : ∃ z ∈ K, τ z≠z) (involution : ∀ z∈K, τ z∈K ∧ τ (τ z)=z)
    (action : ∀ u : (ZMod N)ˣ, (ξ u=1 ∧ ∀ z∈K, Q.conjugation u z=z) ∨
      (ξ u= -1 ∧ ∀ z∈K, Q.conjugation u z=τ z))
    {O I : Type*} [Fintype O] [Fintype I] (χ : O ⊕ I → GrothendieckRing (Cover sd) →+* ℂ)
    (inj : Function.Injective χ) (ordinary : ∀ o, χ (.inl o) (GrothendieckRing.of (signObject sd))=1)
    (signed : ∀ i, χ (.inr i) (GrothendieckRing.of (signObject sd))= -1) :
    let f i := codegree (χ i)/2
    let δ i := ‖(f i)⁻¹ - (τ (f i))⁻¹‖^2
    let Fplus := ∑ o : O, δ (.inl o)
    let Fminus := ∑ i : I, δ (.inr i)
    Fminus+2*Fplus ≤ 8/(ξ.conductor:ℝ) ∧ Fminus ≤ 2*((ξ.conductor.gcd 4:ℝ)/ξ.conductor) := by
  intro f δ plus minus
  let σ (b : Bool) : ℂ ≃+* ℂ := if b then τ else RingEquiv.refl ℂ
  let η (b : Bool) : ℂ := if b then -1 else 1
  have sep : Function.Injective fun b => (σ b).toRatAlgEquiv.toAlgHom.comp (signedDimensionField sd).val := by
    intro i j eq
    obtain ⟨x,mem,ne⟩ := nontrivial
    have h := DFunLike.congr_fun eq ⟨x,mem⟩
    change σ i x=σ j x at h
    cases i <;> cases j <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  have orbit (u : (ZMod N)ˣ) : ∃ π : Equiv.Perm Bool, (∀ b, η b=ξ u*η (π b)) ∧
      ∀ b z, z∈K → Q.conjugation u (σ b z)=σ (π b) z := by
    rcases action u with ⟨v,h⟩|⟨v,h⟩
    · refine ⟨Equiv.refl _,fun b => by simp [v],fun b z mem => ?_⟩
      cases b
      · exact h _ mem
      · exact h _ (involution z mem).1
    · refine ⟨Equiv.boolNot,fun b => by cases b <;> simp [η,v,Equiv.boolNot],fun b z mem => ?_⟩
      cases b
      · exact h _ mem
      · exact (h _ (involution z mem).1).trans (involution z mem).2
  have bounds := ordinary_signed_conductor_bounds sd Q σ (conjugate_pivotal_character_injective sd σ sep)
    χ inj ordinary signed ξ η (fun b => by cases b <;> simp [η]) (fun u => by
      obtain ⟨π,v,h⟩ := orbit u
      exact ⟨π,v,fun b W => h b _ (normalized_vacuum_mem sd W)⟩)
  simpa [plus,minus,δ,f,Fintype.sum_bool,η,σ,sub_eq_neg_add,show (4:ℝ)*2=8 by norm_num] using bounds

end CatLib.SelfDualSphericalization
