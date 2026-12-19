/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:27:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.ExchangeInduction
public import CatLib.TensorCategory.Module.InductionSymmetry
public import CatLib.TensorCategory.Center.TranslationRealization
public import CatLib.FusionCategory.Center.FactorizableRestriction

/-! # Realization of the positive stabilizer by invertible module categories -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter MonoidallyIsomorphic BraidedAutEquivClass
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]
set_option backward.isDefEq.respectTransparency false

local instance realizationColimits {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (X : C) :
    PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance realizationAdditive {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (m : M) :
    (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _

/-- Theorem 4.3, realization direction. The prescribed class is the
normalized center transport of an exact indecomposable module. Both
induction functors are equivalences. The right action in the Morita
presentation is identified monoidally with negative induction. -/
theorem realize_stabilizer (g : trivialOn k (Center.ofBraided C)) :
    ∃ (M : Type (max u v)) (_ : Category.{v} M) (_ : Abelian M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M k)
      (_ : FiniteAbelianCategory k M) (_ : IsExactModuleAction C M)
      (_ : IsIndecomposableModuleCategory k C M)
      (a : (reverseBraided (A := C) ⋙ centerAction C M k ⋙
        Center.forget (DualModuleCategory C M k)).IsEquivalence),
      (positiveInduction k C M).IsEquivalence ∧ inductionStabilizer k a = g ∧
      ∃ e : MoritaDualEquivalence (C := C) (D := C) k M,
        MonoidallyIsomorphic (negativeInduction k C M) e.equiv.functor := by
  let H := Quotient.out g.val
  have v : of H = g.val := Quotient.out_eq _
  have h := (mem_trivialOn k (Center.ofBraided C) H).mp (v.symm ▸ g.property)
  obtain ⟨E,r⟩ := undo_exchange H
  obtain ⟨M,c,a,l,b,lin,fin,ex,ind,hf,P,p,ep,add,lp,w⟩ := CentralEnd.realize E.symm
  let : P.asEquivalence.functor.Monoidal := p
  let : P.asEquivalence.functor.Additive := add
  let : P.asEquivalence.functor.Linear k := lp
  obtain ⟨e,t⟩ := CentralEnd.recover_action E hf P.asEquivalence w
  obtain ⟨q,i,j⟩ := recognize_square (centerAction C M k) e.equiv.functor h r t
  have n : (reverseBraided (A := C) ⋙ centerAction C M k ⋙
      Center.forget (DualModuleCategory C M k)).IsEquivalence := q
  refine ⟨M,c,a,l,b,lin,fin,ex,ind,n,(inductions_iff k C M).mpr n,?_,e,?_⟩
  · exact Subtype.ext (((inductionStabilizer_eq_iff k n H).mpr j).symm.trans v)
  · exact ((assoc _ _ _).symm.whiskerLeft (unmopFunctor C)).trans i

/-- Corollary 4.6, surjectivity of the boundary for factorizable finite
tensor categories over an algebraically closed field. -/
theorem realize_boundary {A : Type*} [Category* A] [Abelian A] [Linear k A]
    {T : DeligneTensorProduct.{v,max u v} k C C A} (h : IsFactorizable k C T)
    (g : BraidedAutEquivClass k C) :
    ∃ (M : Type (max u v)) (_ : Category.{v} M) (_ : Abelian M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M k)
      (_ : FiniteAbelianCategory k M) (_ : IsExactModuleAction C M)
      (_ : IsIndecomposableModuleCategory k C M)
      (a : (reverseBraided (A := C) ⋙ centerAction C M k ⋙
        Center.forget (DualModuleCategory C M k)).IsEquivalence),
      (positiveInduction k C M).IsEquivalence ∧
        restrictionHom k C (inductionStabilizer k a) = g := by
  obtain ⟨f,r⟩ := restriction_surjective h g
  obtain ⟨M,c,a,l,b,lin,fin,ex,ind,n,p,q,_⟩ := realize_stabilizer f
  exact ⟨M,c,a,l,b,lin,fin,ex,ind,n,p,(congrArg (restrictionHom k C) q).trans r⟩

end CatLib.DualModuleCategory
