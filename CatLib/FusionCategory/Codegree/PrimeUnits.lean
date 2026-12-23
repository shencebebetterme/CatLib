/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:36:19 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.PrimeCodegrees
public import CatLib.FusionCategory.Center.TransferSupport

/-! # The sum of inverse units over the irreducible representations -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
open IntermediateField
variable (P : PivotalStructure C) (hs : P.IsSpherical)
    {p : ℕ} (hp : p.Prime) (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (p:ℂ))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
attribute [local instance] centerRigid
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ)
local notation "f" => representationCodegree ρ
include P hs hp dim


/-- The real subfield of the cyclotomic field of order n. -/
def realField (n : ℕ) : IntermediateField ℚ ℂ :=
  indicatorValueField ℂ n ⊓ {
    toSubalgebra := (Complex.conjAe.restrictScalars ℚ).toAlgHom.equalizer (AlgHom.id ℚ ℂ)
    inv_mem' := by
      intro x hx
      change conj x = x at hx
      change conj x⁻¹ = x⁻¹
      rw [map_inv₀,hx] }

include irr in
/-- Realize f/p as a unit in the integers of any number field containing f.
Taking K = ℚ(f) gives Lemma 5.1. -/
theorem formal_unit (K : IntermediateField ℚ ℂ) (mem : (f) ∈ K) :
    ∃ u : (integralClosure ℤ K)ˣ, (f) = (p:ℂ) * (u.val.val : ℂ) := by
  obtain ⟨a,b⟩ := formal_units P hs hp dim ρ irr
  let x : K := ⟨(f)/p,div_mem mem (K.natCast_mem p)⟩
  let y : K := ⟨(p:ℂ)/(f),div_mem (K.natCast_mem p) mem⟩
  have xp : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B:=ℂ)).mp a
  have yp : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B:=ℂ)).mp b
  let X : integralClosure ℤ K := ⟨x,xp⟩
  let Y : integralClosure ℤ K := ⟨y,yp⟩
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have inv : X*Y = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change (f)/p * ((p:ℂ)/(f)) = 1
    rw [div_mul_div_cancel₀ nz,div_self (of_representation ρ irr).ne]
  refine ⟨Units.mkOfMulEqOne X Y inv,?_⟩
  exact (mul_div_cancel₀ _ nz).symm

include irr in
theorem real_unit :
    ∃ u : (integralClosure ℤ (realField p))ˣ, (f) = (p:ℂ) * (u.val.val : ℂ) :=
  formal_unit P hs hp dim ρ irr (realField p)
    (IntermediateField.mem_inf.mpr (formal_prime_field P hs hp dim ρ irr))

attribute [local instance] fusionCategory_center FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]
local notation "S" => inducedUnitSupport (C:=C)
local notation "U" => centralInductionObj ℂ (𝟙_ C)

/-- Schopieray, Proposition 5.4. The index set is the support of induction.
`unique_transfer` identifies it with the irreducible representations.
The weights are their vector space dimensions. -/
theorem unit_sum :
    ∃ u : ↥(S) → (integralClosure ℤ (realField p))ˣ,
      (∀ b : ↥(S), representationCodegree (transferRepresentation P b.1.rep) =
        (p:ℂ) * ((u b).val.val : ℂ)) ∧
      (∑ b : ↥(S), (Module.finrank ℂ (b.1.rep ⟶ U) : ℂ) * ((u b).val.val : ℂ)⁻¹) = p := by
  have units (b : ↥(S)) : ∃ u : (integralClosure ℤ (realField p))ˣ,
      representationCodegree (transferRepresentation P b.1.rep) = (p:ℂ) * (u.val.val : ℂ) := by
    let := support_nontrivial _ b.2
    exact real_unit P hs hp dim _ (transfer_irreducible P b.1.rep)
  choose u hu using units
  refine ⟨u,hu,?_⟩
  have eq := support_trace P hs
  rw [dim,Finset.sum_subtype (S) (fun b => Iff.rfl)] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro b _
  rw [hu,div_mul_eq_div_div,div_self (by exact_mod_cast hp.ne_zero),one_div]

end CatLib.Codegree
