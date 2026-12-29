/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:09:45 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointClasses
public import CatLib.FusionCategory.Braid.GeneratorComparison
public import CatLib.FusionCategory.Grothendieck.RealizationChoices

/-! # The two braidings of a fixed adjoint A₂ tensor category

Every braiding on the given tensor product is determined by the crossing
on the generator. The projector formula identifies that crossing with
one of the two choices of orientation of its intrinsic dimension. Even a
tensor autoequivalence interchanging the dual simples preserves the choice.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory FusionTable TensorLink
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)
local notation "gen" => SimpleClass.rep (e 3)

/-- The orientation attached to a braiding on a specified tensor product. -/
def orientation (b : BraidedCategory C) : ℂ :=
  letI := b
  twistScalar ℂ (ribbon h).some (e 3)

include h

theorem orientation_eq [b : BraidedCategory C] (r : RibbonStructure C) :
    orientation h b = twistScalar ℂ r (e 3) := by
  let := (unique_ribbon h).some
  exact congrArg (fun s : RibbonStructure C => twistScalar ℂ s (e 3))
    (Subsingleton.elim (ribbon h).some r)

theorem orientation_spec (b : BraidedCategory C) :
    IsPrimitiveRoot (orientation h b) 7 ∧ globalDim ℂ C = pairDimension (orientation h b) := by
  let := b
  let := BraidedFusionCategory.ofExisting ℂ C
  let r := (ribbon h).some
  refine ⟨primitive h r,?_⟩
  rw [global_dimension h r,dim h r]
  rfl

theorem orientation_reverse (b : BraidedCategory C) :
    orientation h (@reverseBraiding C _ _ b) = (orientation h b)⁻¹ := by
  let := b
  let r := (ribbon h).some
  have eq := reverseRibbon_twist_over ℂ r (e 3)
  let s := r.reverse
  let := reverseBraiding C
  exact (orientation_eq h s).trans eq

private theorem orientation_crossing (b : BraidedCategory C)
    (v : Retract (e 4).rep (gen ⊗ gen)) :
    (@BraidedCategory.braiding C _ _ b gen gen).hom = operator (orientation h b) v := by
  let := b
  let := BraidedFusionCategory.ofExisting ℂ C
  exact crossing_eq h (ribbon h).some v

/-- The actual braiding is fixed by the orientation, without quotienting. -/
theorem orientation_injective : Function.Injective (orientation h) := by
  intro b c w
  refine braiding_ext_of_levels (k := ℂ) (X := gen) ?_ b c ?_
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have p : 0 < Module.finrank ℂ ((e i).rep ⟶ tower gen 6) := by
      rw [sixth_multiplicity h]
      exact (by decide : ∀ i : Fin 5, 0 < ![5,16,9,5,10] i) i
    obtain ⟨v⟩ := ((IsMultifusionCategory.semisimple (k := ℂ) (tower gen 6)).retract_iff_finrank_pos ℂ).mpr p
    exact ⟨6,⟨v.trans (ActionLink.towerLevel gen 6).retract⟩⟩
  obtain ⟨v⟩ := (projector_retracts h).1
  rw [orientation_crossing h b v,orientation_crossing h c v,w]

/-- No tensor autoequivalence identifies the two opposite braidings. -/
theorem braided_equiv_iff_eq (b c : BraidedCategory C) :
    @IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c ↔ b = c := by
  let step (b : BraidedCategory C) : @BraidedFusionCategory ℂ _ C _ := by
    let := b
    exact BraidedFusionCategory.ofExisting ℂ C
  exact (@braided_iff C C _ (step b) _ (step c) e e h h
    (letI := b; (ribbon h).some) (letI := c; (ribbon h).some)).trans
      (orientation_injective h).eq_iff

theorem existsUnique_braiding (q : ℂ) :
    (∃! b, orientation h b = q) ↔ IsPrimitiveRoot q 7 ∧ globalDim ℂ C = pairDimension q := by
  constructor
  · rintro ⟨b,rfl,_⟩
    exact orientation_spec h b
  rintro ⟨p,d⟩
  obtain ⟨b⟩ := admits_braiding h
  obtain ⟨w,r⟩ := orientation_spec h b
  suffices ∃ c, orientation h c = q by
    obtain ⟨c,i⟩ := this
    exact ⟨c,i,fun _ k => orientation_injective h (k.trans i.symm)⟩
  rcases (pairDimension_eq_iff _ _ p w).mp (d.symm.trans r) with a|a
  · exact ⟨b,a.symm⟩
  exact ⟨@reverseBraiding C _ _ b,(orientation_reverse h b).trans a.symm⟩

theorem braiding_cases (b c : BraidedCategory C) :
    c = b ∨ c = @reverseBraiding C _ _ b := by
  obtain ⟨p,d⟩ := orientation_spec h b
  obtain ⟨w,r⟩ := orientation_spec h c
  rcases (pairDimension_eq_iff _ _ w p).mp (r.symm.trans d) with a|a
  · exact .inl (orientation_injective h a)
  exact .inr (orientation_injective h (a.trans (orientation_reverse h b).symm))

theorem card_braidings : Nat.card (BraidedCategory C) = 2 := by
  obtain ⟨b⟩ := admits_braiding h
  refine Nat.card_eq_two_iff.mpr ⟨b,@reverseBraiding C _ _ b,?_,?_⟩
  · exact fun e => Complex.primitive_ne_inv (by decide : 2 < 7) (orientation_spec h b).1
      ((congrArg (orientation h) e).trans (orientation_reverse h b))
  exact Set.eq_univ_of_forall fun c => by simpa using braiding_cases h b c

theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 2 := by
  let : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun _ => (unique_ribbon h).some
  exact (Nat.card_congr (Equiv.sigmaUnique _ _ : RibbonChoices C ≃ BraidedCategory C)).trans
    (card_braidings h)

end

local notation "F" => BraidedRealization.forgetBraiding ℂ laws
local notation "G" => RibbonRealization.forgetRibbon ℂ laws

theorem forget_surjective : Function.Surjective ((F) : Quotient braidedRel → Quotient tensorRel) := by
  intro x
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  obtain ⟨b⟩ := admits_braiding P.table_eq
  exact ⟨Quotient.mk _ (P.withBraiding b),rfl⟩

theorem tensor_forget (x : Quotient braidedRel) :
    (tensor_classification.classesEquiv ((F) x)).val =
      pairDimension (braided_classification.classesEquiv x).val := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  exact model_global ⟨P,canonicalRibbon P⟩

theorem same_tensor (x y : Quotient braidedRel) :
    (F) x = (F) y ↔ (braided_classification.classesEquiv x).val =
      (braided_classification.classesEquiv y).val ∨ (braided_classification.classesEquiv x).val =
      (braided_classification.classesEquiv y).val⁻¹ := by
  rw [← tensor_classification.classesEquiv.injective.eq_iff,Subtype.ext_iff,tensor_forget,tensor_forget]
  exact pairDimension_eq_iff _ _ (braided_classification.classesEquiv x).property
    (braided_classification.classesEquiv y).property

theorem card_braided_fiber (x : Quotient tensorRel) :
    Nat.card {y : Quotient braidedRel // (F) y = x} = 2 :=
  Complex.natCard_primitivePair_fiber (by decide : 2 < 7)
    braided_classification.classesEquiv (F) forget_surjective same_tensor x

theorem card_ribbon_fiber (x : Quotient braidedRel) :
    Nat.card {y : Quotient ribbonRel // (G) y = x} = 1 := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  let := (unique_ribbon P.table_eq).some
  rw [← Nat.card_congr P.ribbonChoiceClasses]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end CatLib.AdjointThreeFour
