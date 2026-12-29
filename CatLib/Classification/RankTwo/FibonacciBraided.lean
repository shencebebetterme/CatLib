/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:28:21 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciRule
public import CatLib.FusionCategory.Fibonacci.Twist
public import CatLib.FusionCategory.BraidedResize
public import CatLib.Modular.PositiveTwist
public import CatLib.Modular.ReverseRibbonData
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # The complete braided invariant of the Fibonacci rule

Every braided equivalence preserves the unique ribbon structure. Its
nontrivial twist eigenvalue is a primitive fifth root. Conversely the
eigenvalue determines the two crossing channels, so equality gives an
actual linear braided equivalence, including preservation of the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe v w
namespace Numbering
section Transport
variable {C D : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C]
  [CategoryTheory.Category.{w} D] [FusionCategory ℂ D] (N : Numbering C) (M : Numbering D)

variable [BraidedCategory C] [BraidedCategory D] (r : RibbonStructure C) (s : RibbonStructure D)

include N

/-- Even a fully faithful braided embedding out of this category respects twists. -/
theorem preserves (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful] :
    TensorCategory.PreservesTwist F r.θ s.θ := by
  let := N.uniquePivot
  exact r.map_of_unique_pivot s F

theorem ribbon_iff_braided :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔ TensorCategory.IsBraidedEquivalent ℂ C D := by
  let := N.uniquePivot
  exact r.ribbon_iff_braided_of_unique_pivot ℂ s

theorem twist_eq (h : TensorCategory.IsBraidedEquivalent ℂ C D) :
    twistScalar ℂ r (N.label 1) = twistScalar ℂ s (M.label 1) := by
  obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C D).mp h
  let := BraidedFusionCategory.ofExisting ℂ D
  rw [N.generator_map M E]
  symm
  apply twistScalar_of_iso s _ (SimpleClass.mapRepIso E.functor _)
  rw [← N.preserves r s E.functor, ← twistScalar_smul_id ℂ r, Functor.map_smul]
  exact congrArg (twistScalar ℂ r (N.label 1) • ·) (E.functor.map_id (N.label 1).rep)

end Transport
end Numbering

variable {C D : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C]
    [CategoryTheory.Category.{w} D] [FusionCategory ℂ D] [BraidedCategory D]

namespace Numbering
variable (N : Numbering C) (M : Numbering D) (r : RibbonStructure C) (s : RibbonStructure D)

/-- Transport to the universe in which the channel comparison is constructed. -/
private theorem small_model (N : Numbering C) :
    ∃ (A : Type 1) (_ : CategoryTheory.Category.{0} A) (_ : BraidedFusionCategory ℂ A)
      (_ : Numbering A), TensorCategory.IsBraidedEquivalent ℂ C A := by
  obtain ⟨A,c,f,⟨e⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  exact ⟨A,c,f,N.map e.symm.equiv,
    (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C A).mpr ⟨e.symm⟩⟩

theorem primitive : IsPrimitiveRoot (twistScalar ℂ r (N.label 1)) 5 := by
  obtain ⟨A,c,f,P,h⟩ := N.small_model
  obtain ⟨s⟩ := P.ribbon
  rw [N.twist_eq P r s h]
  obtain ⟨_,d,⟨S⟩⟩ := Split.from_table P.label P.unit P.square
  exact (Split.primitive_by_twist s _ d S).1

/-- The crossing determined by the eigenvalue gives the converse to transport. -/
theorem braided_iff :
    TensorCategory.IsBraidedEquivalent ℂ C D ↔
      twistScalar ℂ r (N.label 1) = twistScalar ℂ s (M.label 1) := by
  refine ⟨N.twist_eq M r s,fun h => ?_⟩
  obtain ⟨A,c,f,P,e⟩ := N.small_model
  obtain ⟨B,c',f',Q,g⟩ := M.small_model
  obtain ⟨p⟩ := P.ribbon
  obtain ⟨q⟩ := Q.ribbon
  rw [N.twist_eq P r p e,M.twist_eq Q s q g] at h
  obtain ⟨⟨v⟩,d,⟨S⟩⟩ := Split.from_table P.label P.unit P.square
  obtain ⟨⟨w⟩,d',⟨T⟩⟩ := Split.from_table Q.label Q.unit Q.square
  exact e.trans (((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ A B).mpr
    (Split.same_twist p q v w d d' S T h)).trans g.symm)

theorem ribbon_iff :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔
      twistScalar ℂ r (N.label 1) = twistScalar ℂ s (M.label 1) :=
  (N.ribbon_iff_braided r s).trans (N.braided_iff M r s)

end Numbering

theorem twist_primitive_of_nonunit (rank : Nat.card (SimpleClass C) = 2)
    (np : ¬ IsPointedTensorCategory (C := C)) (r : RibbonStructure C)
    (i : SimpleClass C) (ne : i ≠ fusionUnitClass ℂ) : IsPrimitiveRoot (twistScalar ℂ r i) 5 := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  rw [← N.generator_eq ne]
  exact N.primitive r

/-- Reversing the braiding changes the primitive fifth root to its inverse. -/
theorem not_braided_reverse (rank : Nat.card (SimpleClass C) = 2)
    (np : ¬ IsPointedTensorCategory (C := C)) :
    ¬ @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ _ (reverseBraiding C) := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  obtain ⟨r⟩ := N.ribbon
  intro h
  have q := (@Numbering.twist_eq C C _ _ _ _ N N _ (reverseBraiding C) r r.reverse h).trans (reverseRibbon_twist_over ℂ r (N.label 1))
  have p := N.primitive r
  apply (p.pow_of_coprime 2 (by decide)).ne_one (by decide)
  rw [sq]
  exact (congrArg (twistScalar ℂ r (N.label 1) * ·) q).trans (mul_inv_cancel₀ (p.ne_zero (by decide)))

end CatLib.Fibonacci
