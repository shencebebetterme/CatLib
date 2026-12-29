/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:00:06 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FibonacciGenerators
public import CatLib.FusionCategory.Witt.PointedField

/-! # The four Fibonacci classes in characteristic zero

Each of the four complex classes has a nonpointed rank-two representative
over the given algebraically closed field. Conversely the rank and dimension
comparison detects all such classes. The representatives are chosen by
descent, so their numbering depends on the chosen scalar embeddings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- The complex comparison preserves exactly the rank-two nonpointed generators. -/
theorem fieldComparison_fibonacci :
    (fibonacciSubgroup k).map (fieldComparison k).toAddMonoidHom = fibonacciSubgroup ℂ := by
  rw [fibonacciSubgroup,fibonacciSubgroup,AddMonoidHom.map_closure]
  apply congrArg AddSubgroup.closure
  ext x
  obtain ⟨y,rfl⟩ := (fieldComparison k).surjective x
  constructor
  · rintro ⟨z,h,e⟩
    have : z = y := (fieldComparison k).injective e
    subst z
    exact (fieldComparison_nonpointed k y 2).mpr h
  exact fun h => ⟨y,(fieldComparison_nonpointed k y 2).mp h,rfl⟩

theorem exists_fibonacciModelOver (i : Bool × Bool) :
    ∃ X : Model k, X.IsFibonacciType ∧ fieldComparison k (classOf X) = fibonacciClass i.1 i.2 := by
  let x := (fieldComparison k).symm (fibonacciClass i.1 i.2)
  let N := ofFibonacciNumbering (Fibonacci.orientedModel i.1 i.2)
  have p : fieldComparison k x = fibonacciClass i.1 i.2 :=
    (fieldComparison k).apply_symm_apply _
  obtain ⟨X,h,e⟩ := (fieldComparison_nonpointed k x 2).mp
    ⟨ofFibonacci (Fibonacci.orientedModel i.1 i.2),⟨N.rank,N.nonpointed⟩,
      (fibonacciClass_eq i.1 i.2).symm.trans p.symm⟩
  exact ⟨X,h,by rw [e,p]⟩

/-- A categorical representative with the specified tensor form and orientation. -/
def fibonacciModelOver (i : Bool × Bool) : Model k :=
  (exists_fibonacciModelOver k i).choose

theorem fibonacciModelOver_type (i : Bool × Bool) :
    (fibonacciModelOver k i).IsFibonacciType :=
  (exists_fibonacciModelOver k i).choose_spec.1

theorem fibonacciModelOver_class (i : Bool × Bool) :
    fieldComparison k (classOf (fibonacciModelOver k i)) = fibonacciClass i.1 i.2 :=
  (exists_fibonacciModelOver k i).choose_spec.2

namespace Model.IsFibonacciType
variable {k} {X : Model k}

theorem unique_class (h : X.IsFibonacciType) :
    ∃! i : Bool × Bool, fieldComparison k (classOf X) = fibonacciClass i.1 i.2 := by
  obtain ⟨N⟩ := (Model.isFibonacciType_iff _).mp h.complex
  rw [← X.complexRepresentative_class]
  exact fibonacci_unique_class (X:=X.complexRepresentative) N

theorem unique_representative (h : X.IsFibonacciType) :
    ∃! i, classOf X = classOf (fibonacciModelOver k i) := by
  have u (i : Bool × Bool) : classOf X = classOf (fibonacciModelOver k i) ↔
      fieldComparison k (classOf X) = fibonacciClass i.1 i.2 := by
    rw [← (fieldComparison k).injective.eq_iff,fibonacciModelOver_class]
  simpa only [u] using h.unique_class

theorem unique_model (h : X.IsFibonacciType) :
    ∃! i : Bool × Bool, Nonempty (LinearBraidedEquivalence k X.C (fibonacciModelOver k i).C) := by
  simpa only [fun i => class_eq_iff_braided (X:=X) (Y:=fibonacciModelOver k i) h.anisotropic
    (fibonacciModelOver_type k i).anisotropic] using h.unique_representative

end Model.IsFibonacciType

/-- Witt classes are a complete invariant on this family. -/
theorem fibonacci_classified :
    ClassifiedBy (modelEquivalence (fun X : Model k => X.IsFibonacciType))
      (fun X => classOf X.val) (fun x => ∃ X : Model k, X.IsFibonacciType ∧ classOf X = x) :=
  anisotropic_classified _ (fun _ h => h.anisotropic)

/-- Exactly the four oriented models, as elements of the Witt group. -/
def fibonacciClasses : Bool × Bool ≃
    {x : WittGroup k // ∃ X : Model k, X.IsFibonacciType ∧ classOf X = x} :=
  representedClasses (fibonacciModelOver k) (fibonacciModelOver_type k)
    (fun _ h => h.unique_representative)

theorem card_fibonacciClasses :
    Nat.card {x : WittGroup k // ∃ X : Model k, X.IsFibonacciType ∧ classOf X = x} = 4 := by
  rw [← Nat.card_congr (fibonacciClasses k)]
  simp

theorem card_fibonacci_braided :
    Nat.card (Quotient (modelEquivalence (fun X : Model k => X.IsFibonacciType))) = 4 := by
  rw [Nat.card_congr (fibonacci_classified k).classesEquiv,card_fibonacciClasses]

/-- The two independent infinite cycles over an arbitrary ground field. -/
def fibonacciCoordinatesOver : ℤ × ℤ ≃+ fibonacciSubgroup k :=
  fibonacciCoordinates.trans (comparisonSubgroup k (fieldComparison_fibonacci k))

@[simp] theorem fibonacciCoordinatesOver_val (m n : ℤ) :
    (fibonacciCoordinatesOver k (m,n)).val =
      m • classOf (fibonacciModelOver k (false,false)) +
      n • classOf (fibonacciModelOver k (true,false)) := by
  apply (fieldComparison k).injective
  rw [fibonacciCoordinatesOver,AddEquiv.trans_apply,comparisonSubgroup_val,
    fibonacciCoordinates_val,map_add,map_zsmul,map_zsmul,
    fibonacciModelOver_class,fibonacciModelOver_class]
  rfl

namespace FibonacciProduct
variable {k} {L : List (Model k)}

open scoped Classical in
theorem signedMultiplicity_complex (L : List (Model k)) (x : WittGroup k) :
    signedMultiplicity (L.map Model.complexRepresentative) (fieldComparison k x) =
      signedMultiplicity L x := by
  have e : (L.map Model.complexRepresentative).map classOf =
      (L.map classOf).map (fieldComparison k) := by
    simp [List.map_map,Function.comp_def,Model.complexRepresentative_class]
  rw [signedMultiplicity,e,← map_neg,
    List.count_map_of_injective _ _ (fieldComparison k).injective,
    List.count_map_of_injective _ _ (fieldComparison k).injective,signedMultiplicity]

theorem coordinatesOver (l : Letters L) :
    classOf (Model.tensorList L) =
      signedMultiplicity L (classOf (fibonacciModelOver k (false,false))) •
        classOf (fibonacciModelOver k (false,false)) +
      signedMultiplicity L (classOf (fibonacciModelOver k (true,false))) •
        classOf (fibonacciModelOver k (true,false)) := by
  apply (fieldComparison k).injective
  rw [← Model.tensorList_complex_class,coordinates l.complex,map_add,map_zsmul,map_zsmul,
    ← signedMultiplicity_complex L,← signedMultiplicity_complex L,
    fibonacciModelOver_class,fibonacciModelOver_class]
  rfl

end FibonacciProduct

section Unbundled
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (r : Nat.card (SimpleClass C) = 2) (np : ¬ IsPointedTensorCategory (C:=C))
include r np

omit [CharZero k] [BraidedCategory C] in
private theorem transfer_rank {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D]
    (e : SimpleClass C ≃ SimpleClass D)
    (d : fusionGlobalFPDim (C:=C) k = fusionGlobalFPDim (C:=D) l) :
    Nat.card (SimpleClass D) = 2 ∧ ¬ IsPointedTensorCategory (C:=D) := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype l D
  refine ⟨(Nat.card_congr e.symm).trans r,?_⟩
  rwa [pointed_iff_globalFPDim_eq_rank l,← d,← Fintype.card_congr e,
    ← pointed_iff_globalFPDim_eq_rank k]

/-- Any braiding on a nonpointed rank-two fusion category is nondegenerate. -/
theorem nondegenerate_of_nonpointed_rankTwo : IsMugerNondegenerate C := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨D,c,b,⟨a⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨u,v⟩ := transfer_rank k r np (l:=ℂ) a.labels a.globalFPDim
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci u).mp v
  obtain ⟨t⟩ := N.ribbon
  exact a.nondegenerate_iff.mpr (t.isMugerNondegenerate_of_isModular ℂ (N.modular t))

/-- Any universe of objects and morphisms is allowed on the input. -/
theorem exists_fibonacci_model :
    ∃ X : Model k, X.IsFibonacciType ∧ Nonempty (LinearBraidedEquivalence k C X.C) := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨D,c,b,⟨E⟩⟩ := BraidedFusionCategory.exists_standard_model k C
  let U := ofCategory k D (IsMugerNondegenerate.of_equivalence E.symm.equiv.functor
    (nondegenerate_of_nonpointed_rankTwo k r np))
  exact ⟨U,transfer_rank k r np (l:=k) (SimpleClass.equivOfEquivalence E.equiv).symm
    (fusionGlobalFPDim_equivalence k E.equiv).symm,⟨E.symm⟩⟩

/-- Unlabelled braided classification over any algebraically closed
characteristic-zero field, with no pivotal or ribbon hypothesis. -/
theorem unique_fibonacci_form :
    ∃! i : Bool × Bool, Nonempty (LinearBraidedEquivalence k C (fibonacciModelOver k i).C) := by
  obtain ⟨X,h,⟨e⟩⟩ := exists_fibonacci_model k r np
  exact unique_model_of_equivalence (X:=X) (fibonacciModelOver k) e h.unique_model

end Unbundled
end CatLib.Witt
