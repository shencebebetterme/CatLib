/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:56:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.Decomposition
public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeylInvariants

/-! # The ordinary finite-type representation ring

The character homomorphism identifies the Grothendieck ring of ordinary
finite-dimensional type-one modules with the Weyl-invariant subring of the
integral group ring. The highest-weight classes are an integral basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open GrothendieckRing

universe u
variable {k I : Type u} [Field k] [Fintype I] {D : Datum k I}

namespace FiniteTypeOne
variable (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType)

/-- Highest-weight classes are independent because their characters are independent. -/
theorem highest_independent :
    LinearIndependent ℤ (fun x => of (highestObject hq hD x)) := by
  refine LinearIndependent.of_comp (characterRingHom hq).toAddMonoidHom.toIntLinearMap ?_
  change LinearIndependent ℤ (fun x => characterRingHom hq (of (highestObject hq hD x)))
  simpa only [characterRingHom_of, formalCharacter_highestObject] using hD.linearIndependent_weylCharacter

variable [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)

include h₂ in
theorem highest_span :
    Submodule.span ℤ (Set.range fun x => of (highestObject hq hD x)) = ⊤ := by
  apply top_unique
  intro v _
  refine add_induction_on (p := fun v => v ∈ Submodule.span ℤ
    (Set.range fun x => of (highestObject hq hD x))) v ?_
    (fun _ _ hx hy => Submodule.add_mem _ hx hy) (fun _ hx => Submodule.neg_mem _ hx)
  intro X
  obtain ⟨n, z, hz⟩ := exists_sum_highest hq hD h₂ X
  rw [hz]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨z j, rfl⟩

/-- The integral basis indexed by dominant weights. -/
def highestBasis : Module.Basis {x : I → ℤ // 0 ≤ x} ℤ (GrothendieckRing (FiniteTypeOne D)) :=
  Module.Basis.mk (highest_independent hq hD) (highest_span hq hD h₂).ge

@[simp] theorem highestBasis_apply (x : {x : I → ℤ // 0 ≤ x}) :
    highestBasis hq hD h₂ x = of (highestObject hq hD x) :=
  Module.Basis.mk_apply _ _ _

include hD h₂ in
theorem characterRingHom_injective : Function.Injective (characterRingHom hq) := by
  let b := highestBasis hq hD h₂
  let w := fun x : {x : I → ℤ // 0 ≤ x} => D.weylCharacter x.val
  have h (v : GrothendieckRing (FiniteTypeOne D)) :
      (Finsupp.linearCombination ℤ w) (b.repr v) = characterRingHom hq v := by
    conv_rhs => rw [← b.linearCombination_repr v]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, b, w,
      highestBasis_apply, characterRingHom_of, formalCharacter_highestObject]
  intro x y he
  rw [← h, ← h] at he
  exact b.repr.injective (hD.linearIndependent_weylCharacter he)

/-- Read the coefficient of a highest-weight class directly from the
character after multiplication by the Weyl denominator. -/
theorem highestBasis_repr (v : GrothendieckRing (FiniteTypeOne D))
    (x : {x : I → ℤ // 0 ≤ x}) :
    (highestBasis hq hD h₂).repr v x = D.weylMultiplicity x.val (characterRingHom hq v) := by
  classical
  have hv : v ∈ Submodule.span ℤ (Set.range fun y => of (highestObject hq hD y)) := by
    rw [highest_span hq hD h₂]
    trivial
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨y, rfl⟩ := h
    dsimp only
    rw [characterRingHom_of, formalCharacter_highestObject,
      hD.weylMultiplicity_character x.property y.property, ← highestBasis_apply hq hD h₂ y,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Subtype.val_inj]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Finsupp.add_apply, map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, Finsupp.smul_apply, map_zsmul, map_smul, ha]

/-- The coefficients of the class of an actual object are nonnegative. -/
theorem highestBasis_repr_nonneg (X : FiniteTypeOne D) (x : {x : I → ℤ // 0 ≤ x}) :
    0 ≤ (highestBasis hq hD h₂).repr (of X) x := by
  classical
  obtain ⟨n, z, hz⟩ := exists_sum_highest hq hD h₂ X
  rw [hz, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [← highestBasis_apply hq hD h₂ (z j), Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

/-- Tensor product multiplicities are the shifted dominant coefficients of
the product of the first alternant with the second character. -/
theorem tensor_multiplicity (x y z : {x : I → ℤ // 0 ≤ x}) :
    (highestBasis hq hD h₂).repr
        (of (highestObject hq hD x) * of (highestObject hq hD y)) z =
      (D.weylAlternant (x.val + D.rho) * D.weylCharacter y.val).coeff (z.val + D.rho) := by
  rw [highestBasis_repr, map_mul, characterRingHom_of, characterRingHom_of,
    formalCharacter_highestObject, formalCharacter_highestObject]
  change (D.weylAlternant D.rho * (_ * _)).coeff _ = _
  rw [← mul_assoc, hD.weylAlternant_rho_mul_weylCharacter]

include hD h₂ in
theorem range_characterRingHom : (characterRingHom hq).range = D.weylInvariants := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine add_induction_on (p := fun v => characterRingHom hq v ∈ D.weylInvariants)
      v ?_ ?_ ?_
    · intro X
      obtain ⟨n, z, hz⟩ := exists_sum_highest hq hD h₂ X
      rw [hz, map_sum]
      refine Subring.sum_mem _ fun i _ => ?_
      rw [characterRingHom_of, formalCharacter_highestObject]
      exact hD.weylCharacter_mem _
    · intro x y hx hy
      rw [map_add]
      exact Subring.add_mem _ hx hy
    · intro x hx
      rw [map_neg]
      exact Subring.neg_mem _ hx
  · intro a ha
    obtain ⟨s, e⟩ := hD.exists_weylCharacter_expansion ha
    refine ⟨∑ x ∈ s, D.weylMultiplicity x.val a • of (highestObject hq hD x), ?_⟩
    simpa only [map_sum, map_zsmul, characterRingHom_of, formalCharacter_highestObject] using e.symm

/-- Identification of the representation ring with the Weyl invariants. -/
def characterRingEquiv : GrothendieckRing (FiniteTypeOne D) ≃+* D.weylInvariants :=
  (RingEquiv.ofBijective (characterRingHom hq).rangeRestrict
    ⟨fun _ _ h => characterRingHom_injective hq hD h₂ (congrArg Subtype.val h),
      (characterRingHom hq).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (range_characterRingHom hq hD h₂))

@[simp] theorem characterRingEquiv_apply (v : GrothendieckRing (FiniteTypeOne D)) :
    (characterRingEquiv hq hD h₂ v).val = characterRingHom hq v :=
  rfl

include hq hD h₂ in
theorem mul_comm (v w : GrothendieckRing (FiniteTypeOne D)) : v * w = w * v := by
  apply characterRingHom_injective hq hD h₂
  rw [map_mul, map_mul, _root_.mul_comm]

end FiniteTypeOne
end CatLib.QuantumGroup
