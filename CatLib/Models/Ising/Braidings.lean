/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:54:04 +08:00
-/
module

public import CatLib.Models.Ising.Indices
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.FusionCategory.Center.NondegeneratePairs

/-! # All braidings on a fixed Ising tensor category

Restriction to the spin line is injective by the hexagon and the fusion
rules. Once one braiding has been chosen, nondegeneracy identifies the
central simples with pairs of simples. Only four pairs can lie above the
spin line. Pulling back the four charged models of the appropriate tensor
sign realizes this bound and proves uniqueness of extension of every
half-braiding on the spin line.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising.Marking
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

local notation "V" => SimpleClass.rep (Categorification.indices Q 1)

/-- The half-braiding induced on the spin line. -/
def spinHalfBraiding (b : BraidedCategory C) : HalfBraiding V :=
  (@Center.ofBraidedObj C _ _ b V).2

private theorem half_ext {X : C} {b c : HalfBraiding X}
    (h : ∀ Y, (b.β Y).hom = (c.β Y).hom) : b = c := by
  have e : b.β = c.β := funext fun Y => Iso.ext (h Y)
  cases b
  cases c
  congr

/-- The tensor square of the spin line contains the remaining two
simples, so its half-braiding determines every crossing. -/
theorem spinHalfBraiding_injective : Function.Injective Q.spinHalfBraiding := by
  intro b c h
  have eq (Y : C) : @BraidedCategory.braiding C _ _ b V Y = @BraidedCategory.braiding C _ _ c V Y :=
    congrArg (fun t : HalfBraiding V => t.β Y) h
  apply braiding_ext_simples ℂ
  intro j
  obtain ⟨i,rfl⟩ := Q.indices.surjective j
  by_cases hi : i = 1
  · subst i
    exact h
  have mult : 0 < Module.finrank ℂ ((Q.indices i).rep ⟶ V ⊗ V) := by
    change 0 < categoryTable ℂ Q.indices 1 1 i
    rw [Q.table]
    exact (by decide : ∀ j, j ≠ 1 → 0 < RankThree.table .ising 1 1 j) i hi
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp mult
  let := mono_of_nonzero_from_simple hf
  apply half_ext
  intro Y
  change (@BraidedCategory.braiding C _ _ b _ Y).hom = (@BraidedCategory.braiding C _ _ c _ Y).hom
  let : Mono (Y ◁ f) := (tensorLeft Y).map_mono f
  apply (cancel_mono (Y ◁ f)).mp
  rw [← @braiding_naturality_left C _ _ b _ _ f, ← @braiding_naturality_left C _ _ c _ _ f,
    @braiding_tensor_left_hom C _ _ b, @braiding_tensor_left_hom C _ _ c, eq]

private abbrev SpinPairs :=
  {p : Fin 3 × Fin 3 // RankThree.table .ising p.1 p.2 1 ≠ 0}

private theorem card_pairs : Nat.card SpinPairs = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- At most four central simples have the spin as their underlying object. -/
theorem card_spinHalfBraiding_le [BraidedCategory C] :
    Nat.card (HalfBraiding V) ≤ 4 := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ C
  let := FusionCategory.ofExisting ℂ (Center C)
  let := SimpleClass.fintype ℂ (Center C)
  let k := (Q.indices.prodCongr Q.indices).trans (Nondegenerate.braidedPairEquiv ℂ Q.nondegenerate)
  have hit (b : HalfBraiding V) : ∃ p : SpinPairs, k p.val = halfBraidingClass ℂ b := by
    obtain ⟨⟨i,j⟩,e⟩ := k.surjective (halfBraidingClass ℂ b)
    let Z : Center C := ⟨V,b⟩
    let : Simple ((Center.forget C).obj Z) := inferInstanceAs (Simple V)
    let : Simple Z := (Center.forget C).simple_of_simple_obj Z
    let u := Nondegenerate.braidedPairLabelRepIso ℂ Q.nondegenerate (Q.indices i) (Q.indices j)
    let t : (Q.indices i).rep ⊗ (Q.indices j).rep ≅ V := (Center.forget C).mapIso
      (u.symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫ SimpleClass.repOfIso Z)
    refine ⟨⟨(i,j), ?_⟩, e⟩
    change RankThree.table .ising i j 1 ≠ 0
    rw [← Q.table]
    exact (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) |>.mpr
      ⟨t.inv, fun z => id_nonzero V (by rw [← t.inv_hom_id,z,Limits.zero_comp])⟩).ne'
  rw [← card_pairs]
  apply Nat.card_le_card_of_injective (fun b => (hit b).choose)
  intro b c h
  apply halfBraidingClass_injective ℂ V
  exact (hit b).choose_spec.symm.trans ((congrArg (fun p : SpinPairs => k p.val) h).trans
    (hit c).choose_spec)


/-- Charge attached to a braiding on this particular tensor category. -/
def braidingParameter (b : BraidedCategory C) : {z : Charge // z.marking.sign = Q.sign} := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact ⟨Q.charge, Q.sign_eq_charge_sign.symm⟩

/-- Realize each allowed braiding on the given category by transport
along an actual strong monoidal equivalence. -/
theorem braidingParameter_surjective : Function.Surjective Q.braidingParameter := by
  rintro ⟨z,hz⟩
  obtain ⟨E,lin,⟨mon⟩,_⟩ := (Q.based_iff_sign z.marking).mpr hz.symm
  obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice E.functor
  let := BraidedFusionCategory.ofExisting ℂ C
  let F : LinearBraidedEquivalence ℂ C z.model.C :=
    { equiv := E
      braided := br
      additive := Functor.additive_of_preserves_binary_products _
      linear := lin }
  exact ⟨b,Subtype.ext (((Q.braided_iff_charge z.marking).mp ⟨F⟩).trans z.marking_charge)⟩

/-- There are exactly four actual braidings and four half-braidings on
the spin line. No quotient by autoequivalences is taken here. -/
theorem card_braidings :
    Nat.card (BraidedCategory C) = 4 ∧ Nat.card (HalfBraiding V) = 4 := by
  let := finite_braidings ℂ C
  let := finite_halfBraidings ℂ V
  have a := Nat.card_le_card_of_surjective _ Q.braidingParameter_surjective
  rw [card_sign_fiber] at a
  have b := Nat.card_le_card_of_injective _ Q.spinHalfBraiding_injective
  obtain ⟨br⟩ := (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide) a)).1
  have c := Q.card_spinHalfBraiding_le
  omega

/-- A bijection on actual braidings, including their existence and uniqueness. -/
def braidings : BraidedCategory C ≃ {z : Charge // z.marking.sign = Q.sign} := by
  let := finite_braidings ℂ C
  let := Fintype.ofFinite (BraidedCategory C)
  let := Nat.finite_of_card_ne_zero ((card_sign_fiber Q.sign).trans_ne (by decide))
  let := Fintype.ofFinite {z : Charge // z.marking.sign = Q.sign}
  exact Equiv.ofBijective Q.braidingParameter
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨Q.braidingParameter_surjective, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Q.card_braidings.1, card_sign_fiber]⟩)

/-- Every half-braiding on the spin line extends uniquely to a braiding. -/
def restrictSpin : BraidedCategory C ≃ HalfBraiding V := by
  let := finite_braidings ℂ C
  let := finite_halfBraidings ℂ V
  let := Fintype.ofFinite (BraidedCategory C)
  let := Fintype.ofFinite (HalfBraiding V)
  exact Equiv.ofBijective Q.spinHalfBraiding
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Q.spinHalfBraiding_injective, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Q.card_braidings.1, Q.card_braidings.2]⟩)

end CatLib.Ising.Marking
