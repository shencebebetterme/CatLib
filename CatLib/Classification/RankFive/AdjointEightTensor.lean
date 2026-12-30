/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:10:43 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEight.TensorForm
public import CatLib.Classification.RankFive.AdjointEightClasses
public import CatLib.Classification.RankFour.FibonacciSquareModels
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
import Mathlib.Tactic.LinearCombination

/-! # Tensor comparison for the level-eight adjoint rule

The pentagon calculation gives a marked equivalence to a scalar conjugate
of the existing even SU(2) category. In particular, every tensor form admits
a braiding. For any such choice, the two exchanged Fibonacci factors have
the same twist, and their common intrinsic dimension determines that of
the equivariantization. This identifies tensor equivalence with equality
of global dimension, or equivalently with agreement of the distinguished
twist up to inversion.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1500000
attribute [local instance] Abelian.hasFiniteBiproducts

local notation "R" => table Model.adjointSU2Level8
local notation "G" => Multiplicative (ZMod 2)

variable {A B : Type*} [Category* A] [Category* B] [FusionCategory ℂ A]
    [FusionCategory ℂ B] {e : Fin 5 ≃ SimpleClass A} (h : categoryTable ℂ e = R)
    {f : Fin 5 ≃ SimpleClass B} (k : categoryTable ℂ f = R)

include h

/-- Every realization has a marked linear tensor equivalence to a scalar
conjugate of the even part, without a chosen braiding or pivotal structure. -/
theorem marked_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ E : A ≌ (model σ.toRingEquiv).C,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (e i).rep ≅ ((model σ.toRingEquiv).labels i).rep) :=
  tensor_form h adjointEight.table_eq

theorem tensor_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsTensorEquivalent ℂ A (model σ.toRingEquiv).C := by
  obtain ⟨σ,E,l,⟨m⟩,_⟩ := marked_model h
  exact ⟨σ,(isTensorEquivalent_iff _ _ _).mpr
    ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩⟩

theorem admits_braiding : Nonempty (BraidedCategory A) := by
  obtain ⟨_,E,_,⟨m⟩,_⟩ := marked_model h
  exact ⟨BraidedCategory.ofFullyFaithful E.functor⟩

/-- The spherical pivot exists even without choosing a braiding on the input. -/
theorem spherical : AdmitsSphericalStructure A := by
  obtain ⟨b⟩ := admits_braiding h
  obtain ⟨r⟩ := ribbon h
  exact ⟨r.toBraidingTwist.toPivotal,r.isSpherical⟩

section Braided
variable [BraidedCategory A] [BraidedCategory B] (r : RibbonStructure A) (s : RibbonStructure B)
local notation "t" => twistScalar ℂ r (e 2)
local notation "w" => twistScalar ℂ s (f 2)

/-- Both Fibonacci factors have dimension `2 - (t + 1/t)`. Their product is
multiplied by two under the order-two equivariantization. -/
theorem global_dimension : globalDim ℂ A = 10 * (1 - (t + t⁻¹)) := by
  obtain ⟨D,c,b,fin,P,u,act,ten,bact,F,p₁,p₂⟩ := exchange h r
  have eq := Fibonacci.Square.dimensions_twists P u
  simp only [Fibonacci.SquareFactors.dimensions,Fibonacci.SquareFactors.twists,Sym2.map_mk,
    Sym2.eq_iff,Fibonacci.Square.dimensionOfTwist,Subtype.mk.injEq,p₁,p₂,or_self] at eq
  have dim : globalDim ℂ A = (Fintype.card G : ℂ) * globalDim ℂ D := by
    let v := simpleDoubleDualIso (C := EquivariantObject G D) ℂ
    rw [FusionCategory.intrinsicDim_eq ℂ A (simpleDoubleDualIso ℂ),
      FusionCategory.intrinsicDim_eq ℂ D (simpleDoubleDualIso ℂ),
      categoricalDimOfIso_equivalence ℂ _ v F.equiv,
      EquivariantObject.globalCategoricalDim ℂ G D (simpleDoubleDualIso ℂ) v]
  have sq := Fibonacci.Square.dimension_quad
    (Fibonacci.Square.dimensionOfTwist ⟨t,primitive h r⟩)
  change (2 - (t + t⁻¹)) ^ 2 = 5 * (2 - (t + t⁻¹)) - 5 at sq
  rw [dim,show Fintype.card G = 2 by simp,Nat.cast_ofNat,P.globalDim,eq.1,eq.2]
  linear_combination 2 * sq

include k

theorem global_dimension_eq_iff :
    globalDim ℂ A = globalDim ℂ B ↔ t = w ∨ t = w⁻¹ := by
  rw [global_dimension h r,global_dimension k s,mul_right_inj' (by norm_num : (10 : ℂ) ≠ 0),
    sub_right_inj]
  exact add_inv_eq_add_inv_iff ((primitive h r).ne_zero (by decide)) ((primitive k s).ne_zero (by decide))

theorem reversed_iff :
    @IsBraidedEquivalent ℂ _ A _ _ _ _ B _ _ _ _ _ (reverseBraiding B) ↔ t = w⁻¹ := by
  rw [← reverseRibbon_twist_over ℂ s (f 2)]
  let sr := s.reverse
  let := reverseBraiding B
  exact braided_iff h k r sr

theorem tensor_iff_braided_or_reverse :
    IsTensorEquivalent ℂ A B ↔ IsBraidedEquivalent ℂ A B ∨
      @IsBraidedEquivalent ℂ _ A _ _ _ _ B _ _ _ _ _ (reverseBraiding B) := by
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  constructor
  · intro a
    rw [braided_iff h k r s,reversed_iff h k r s]
    exact (global_dimension_eq_iff h k r s).mp a.globalDim_eq
  rintro (a|a)
  · exact a.isTensorEquivalent
  let := reverseBraiding B
  exact a.isTensorEquivalent

theorem tensor_iff_twist : IsTensorEquivalent ℂ A B ↔ t = w ∨ t = w⁻¹ := by
  rw [tensor_iff_braided_or_reverse h k,braided_iff h k r s,reversed_iff h k r s]

end Braided

include k

/-- The intrinsic global dimension classifies all unbraided tensor realizations. -/
theorem tensor_iff : IsTensorEquivalent ℂ A B ↔ globalDim ℂ A = globalDim ℂ B := by
  obtain ⟨c⟩ := admits_braiding h
  obtain ⟨d⟩ := admits_braiding k
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  exact (tensor_iff_twist h k r s).trans (global_dimension_eq_iff h k r s).symm

/-- No relabeling is needed in the tensor comparison. -/
theorem marked_tensor (eq : globalDim ℂ A = globalDim ℂ B) :
    ∃ E : A ≌ B, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence E (e i) = f i := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp ((tensor_iff h k).mpr eq)
  exact ⟨E,l,⟨m⟩,map_labels h k E⟩

end CatLib.RankFive.AdjointEight
