/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:42:13 +08:00
-/
import CatLib.Models.SlTwo.EvenTransport
import CatLib.Models.SlTwo.EvenFibers
import CatLib.FusionCategory.Fibonacci.PointedComparison

/-! # Actual structures and forgetful fibers on the odd adjoint rule -/

open CatLib CategoryTheory CatLib.SlTwo CatLib.FusionTable CatLib.FusionCenter

example : Nat.card (BraidedCategory (SU2.evenStandard 1).C) = 1 ∧
    Nat.card (RibbonChoices (SU2.evenStandard 1).C) = 1 :=
  even_one_fixed (SU2.evenStandard 1).labels (SU2.evenStandard 1).table_eq

example : Nat.card (BraidedCategory (SU2.evenStandard 7).C) = 2 :=
  even_card_braidings (ℓ := 7) (by decide) (by decide) (SU2.evenStandard 7).labels
    (SU2.evenStandard 7).table_eq

example : Nat.card (RibbonChoices (SU2.evenStandard 9).C) = 2 :=
  even_card_ribbonChoices (ℓ := 9) (by decide) (by decide) (SU2.evenStandard 9).labels
    (SU2.evenStandard 9).table_eq

section
variable {ℓ : ℕ} {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (h : categoryTable ℂ e = evenTable ℓ)
    (f : Fin (ℓ/2+1) ≃ SimpleClass D) (g : categoryTable ℂ f = evenTable ℓ)
include odd pos h

example (b c : BraidedCategory C) : c = b ∨ c = @reverseBraiding C _ _ b :=
  even_braiding_cases odd pos e h b c

example (b c : BraidedCategory C) :
    @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c ↔ b = c :=
  even_braided_equiv_iff_eq odd pos e h b c

example (z : ℂ) : (∃! b, evenOrientation odd pos e h b = z) ↔
    IsPrimitiveRoot z (ℓ+2) ∧ evenTensorLoop odd pos e h = -z - z⁻¹ :=
  evenOrientation_existsUnique_iff odd pos e h z

variable [b : BraidedCategory C] [d : BraidedCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)

example : IsPrimitiveRoot (twistScalar ℂ r (e ⟨1, by omega⟩)) (ℓ+2) :=
  even_twist_two_primitive odd pos e h r

example (i j : Fin (ℓ/2+1)) :
    twistScalar ℂ r (e i) = evenOrientation odd pos e h b ^ (2*(i.val*(i.val+1))) ∧
    ribbonSimpleDimension r (e i) =
      Transitive.EvenRows.bracket (evenOrientation odd pos e h b) (2*i.val+1) ∧
    r.sMatrix ℂ (e i) (e j) = Transitive.EvenRows.bracket
      (evenOrientation odd pos e h b) ((2*i.val+1)*(2*j.val+1)) :=
  ⟨even_twist_orientation odd pos e h r i, even_dimension_orientation odd pos e h r i,
    even_sMatrix_orientation odd pos e h r i j⟩

include g

example : TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔
    twistScalar ℂ r (e ⟨1,by omega⟩) = twistScalar ℂ s (f ⟨1,by omega⟩) :=
  even_ribbon_iff_twist_two odd pos e h f g r s

example (E : C ≌ D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ] :
    TensorCategory.PreservesTwist E.functor r.θ s.θ ↔ ∀ X Y, PreservesCrossing E.functor X Y :=
  even_preserves_twist_iff odd pos e h f g r s E
end

section
universe u v
variable {ℓ : ℕ} (odd : ℓ % 2 = 1)
local notation "H" => evenTable_laws ℓ
include odd

example (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ H)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ H x = q} = (if ℓ = 1 then 1 else 2) ∧
      Nat.card {x // BraidedRealization.forgetBraiding ℂ H
        (RibbonRealization.forgetRibbon ℂ H x) = q} = (if ℓ = 1 then 1 else 2) :=
  ⟨even_braiding_fiber odd q,even_ribbon_tensor_fiber odd q⟩

example (q : Quotient (BraidedRealization.nondegenerateSetoid.{u,v} H)) :
    Nat.card {x // RibbonRealization.forgetModularRibbon H x = q} = 1 :=
  even_modular_fiber odd q

/-- Independent check using the global primitive-root classification. -/
example (pos : 3 ≤ ℓ) (q : Quotient (Realization.tensorSetoid.{1,0,0} ℂ H)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ H x = q} = 2 := by
  refine Complex.natCard_primitivePair_fiber (n := ℓ+2) (by omega)
    (even_braided_classes odd pos).classesEquiv _ ?_ ?_ q
  · intro a
    obtain ⟨P,rfl⟩ := Quotient.exists_rep a
    obtain ⟨b⟩ := even_exists_braiding odd pos P.labels P.table_eq
    exact ⟨Quotient.mk _ (P.withBraiding b),rfl⟩
  · intro x y
    obtain ⟨P,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep y
    rw [BraidedRealization.forgetBraiding_mk,BraidedRealization.forgetBraiding_mk,
      Quotient.eq,Realization.tensorSetoid_iff]
    exact even_forget_iff odd pos P Q
end

#print axioms CatLib.ArtinBraid.Kauffman.twist_nonvacuum
#print axioms CatLib.SlTwo.even_card_braidings
#print axioms CatLib.SlTwo.even_fixed_counts
#print axioms CatLib.SlTwo.even_braiding_fiber
#print axioms CatLib.SlTwo.even_ribbon_tensor_fiber
#print axioms CatLib.SlTwo.even_modular_fiber
#print axioms CatLib.SlTwo.even_not_braided_reverse
#print axioms CatLib.Fibonacci.PointedFactors.not_braided_reverse
#print axioms CatLib.SlTwo.even_preserves_reverse_iff
#print axioms CatLib.SlTwo.even_preserves_twist_iff
#print axioms CatLib.SlTwo.even_ribbon_iff_twist_two
#print axioms CatLib.SlTwo.even_sMatrix_orientation
