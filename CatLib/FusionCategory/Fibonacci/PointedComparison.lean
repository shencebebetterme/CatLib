/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:34:41 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.PointedFactors
public import CatLib.FusionCategory.Deligne.FactorRecognition
import CatLib.Classification.RankTwo.FibonacciBraided

/-! # Rigidity of the two factors of the Fibonacci times order-two rule

The two rank-two subcategories have intrinsically distinguished labels.
An arbitrary equivalence must therefore restrict to each factor, without
any assumption about its action on a chosen numbering.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.PointedFactors
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    (P : PointedFactors C) (Q : PointedFactors D)

theorem factor_iso (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] [E.functor.Linear ℂ]
    (a i : Fin 2) :
    Nonempty (((P.factor a).property.ι ⋙ E.functor).obj (P.labels a i).rep ≅
      ((Q.factor a).simpleEquiv (Q.labels a i)).val.rep) := by
  rw [Q.label]
  exact ⟨E.functor.mapIso ((P.factor a).underlyingRepIso (P.labels a i)).symm ≪≫
    E.functor.mapIso (eqToIso (congrArg SimpleClass.rep (P.label a i))) ≪≫
    (P.label_iso Q E _).some⟩

theorem tensor_factor (h : TensorCategory.IsTensorEquivalent ℂ C D) (a : Fin 2) :
    TensorCategory.IsTensorEquivalent ℂ (P.factor a).Category (Q.factor a).Category := by
  obtain ⟨E,m,b,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C D).mp h
  let := Fintype.ofEquiv _ P.index
  exact FusionImage.tensor_factor ℂ (A := (P.factor a).Category) ((P.factor a).property.ι ⋙ E.functor)
    (.ofFullyFaithful _) (Q.factor a) (P.labels a) (Q.labels a) (P.factor_iso Q E a)

variable [BraidedCategory C] [BraidedCategory D]

theorem braided_factor (h : TensorCategory.IsBraidedEquivalent ℂ C D) (a : Fin 2) :
    TensorCategory.IsBraidedEquivalent ℂ (P.factor a).Category (Q.factor a).Category := by
  obtain ⟨E,m,b,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C D).mp h
  let := Fintype.ofEquiv _ P.index
  exact FusionImage.braided_factor ℂ (A := (P.factor a).Category) ((P.factor a).property.ι ⋙ E.functor)
    (.ofFullyFaithful _) (Q.factor a) (P.labels a) (Q.labels a) (P.factor_iso Q E a)

theorem ribbon_factor {r : RibbonStructure C} {s : RibbonStructure D}
    (h : RibbonStructure.EquivalentOver ℂ r s) (a : Fin 2) :
    RibbonStructure.EquivalentOver ℂ (r.pullback (P.factor a).property.ι)
      (s.pullback (Q.factor a).property.ι) := by
  obtain ⟨E,w⟩ := h
  let := Fintype.ofEquiv _ P.index
  refine FusionImage.ribbon_factor ℂ (A := (P.factor a).Category) ((P.factor a).property.ι ⋙ E.equiv.functor)
    (.ofFullyFaithful _) (Q.factor a) (P.labels a) (Q.labels a)
    (P.factor_iso Q E.equiv a) _ s (fun X => ?_)
  rw [Functor.comp_map,r.map_pullback,w]
  rfl

include P in
/-- The intrinsic Fibonacci factor rules out a braided equivalence with
the reverse, independently of the braiding or twist on the pointed factor. -/
theorem not_braided_reverse :
    ¬ @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ _ (reverseBraiding C) := by
  let := Fintype.ofEquiv _ P.index
  intro t
  apply Fibonacci.not_braided_reverse P.fibonacci.rank P.fibonacci.nonpointed
  exact @PointedFactors.braided_factor C C _ _ _ _ P P _ (reverseBraiding C) t 1

end CatLib.Fibonacci.PointedFactors
