/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:56:42 +08:00
-/
module

public import CatLib.Classification.RankFive.MixedInvolution
public import CatLib.Classification.RankFive.GradedSpherical
public import CatLib.FusionCategory.NearIntegral.Fibonacci
public import CatLib.FusionCategory.Dimension.MoritaIntegrality

/-!
# Reduction of degenerate rank five to integrality or a mixed involution

The Müger center, if proper and nontrivial, has rank two, three or four.
The last case is near integral with central complement. In the first two
cases there is a nontrivial transparent invertible. The order of the
pointed part then leaves just one possible nonintegral orbit pattern.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "U" => fusionUnitClass (C := C) ℂ
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses ℂ C).centralizer

include rank

private theorem near_of_four (S : ClosedSimpleClasses ℂ C) (four : Fintype.card S.Label = 4) :
    ∃ x : I, ∀ i, S.mem i ↔ i ≠ x := by
  have one : Fintype.card {i // ¬ S.mem i} = 1 := by
    rw [Fintype.card_subtype_compl,four,rank]
  obtain ⟨⟨x,hx⟩,unique⟩ := Fintype.card_eq_one_iff.mp one
  refine ⟨x,fun i => ⟨fun h e => hx (e ▸ h),fun ne => ?_⟩⟩
  by_contra miss
  exact ne (congrArg Subtype.val (unique ⟨i,miss⟩))


theorem integral_of_four_invertibles (four : Fintype.card (P).Label = 4) :
    IsIntegralFusion (C := C) ℂ := by
  obtain ⟨x,mem⟩ := near_of_four rank (P) four
  have near : IsNearIntegralAt ℂ x := ⟨_,mem⟩
  by_cases central : ∀ i : I, i ≠ x → (centralizerClasses ℂ (⊤ : ObjectProperty C)).mem i
  · exact near.integral_of_central central
      (by by_contra irr; exact (by decide : (5:ℕ) ≠ 2) (rank.symm.trans (near.irrational_rank irr)))
  push Not at central
  obtain ⟨i,ni,out⟩ := central
  have dim : fusionFPDim ℂ x.rep ^ 2 = 4 := by
    rw [near.quadratic,near.kappa_eq_zero ni out,Nat.cast_zero,zero_mul,zero_add]
    have one : ∀ i ∈ Finset.univ.erase x, fusionFPDim ℂ i.rep ^ 2 = 1 :=
      fun i hi => by rw [fusionFPDim_rep_of_invertible ℂ i
        ((mem i).mpr (Finset.mem_erase.mp hi).1),one_pow]
    rw [Finset.sum_congr rfl one]
    simp [Finset.card_erase_of_mem,rank]
  have eq : fusionFPDim ℂ x.rep = 2 := by nlinarith [fusionFPDim_rep_pos ℂ x]
  have all (i : I) : ∃ n : ℤ, fusionFPDim ℂ i.rep = n := by
    by_cases ix : i = x
    · exact ⟨2, by simp [ix,eq]⟩
    exact ⟨1,by rw [fusionFPDim_rep_of_invertible ℂ i ((mem i).mpr ix),Int.cast_one]⟩
  choose n hn using all
  intro V
  exact ⟨∑ i : I, (Module.finrank ℂ (i.rep ⟶ V) : ℤ) * n i,
    by rw [fusionFPDim_sum_simples]; simp [hn]⟩

/-- A rank two or three fusion subcategory has a nonunit invertible
*inside it*. This also locates a transparent one in the small-center case. -/
theorem small_subcategory_line (S : ClosedSimpleClasses ℂ C)
    (small : Nat.card (SimpleClass S.Category) = 2 ∨ Nat.card (SimpleClass S.Category) = 3) :
    ∃ i : I, i ≠ U ∧ (P).mem i ∧ S.mem i := by
  let := SimpleClass.fintype ℂ S.Category
  let Q := invertibles ℂ S.Category
  have two : 1 < Nat.card Q.Label := by
    rcases small with h | h
    · have pt := pointed_subcategory_two rank S h
      let e : Q.Label ≃ SimpleClass S.Category :=
        Equiv.subtypeUnivEquiv (fun i => pt i.rep inferInstance)
      rw [Nat.card_congr e,h]
      decide
    have law (a : RankThree.Model) (f : Fin 3 ≃ SimpleClass S.Category)
        (t : (categoryTable ℂ f).Isomorphic (RankThree.table a))
        (good : a ≠ .evenSU2Five) : 1 < Nat.card Q.Label := by
      obtain ⟨M⟩ := (categorification_iff_isomorphic ℂ f (RankThree.table_laws a)).mpr t.symm
      have eq := RankThree.card_tensorInvertible_simples a M
      change 1 < Nat.card {X : SimpleClass S.Category // IsTensorInvertible X.rep}
      rw [eq]
      split_ifs <;> decide
    let f := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h)).symm
    let e := (Equiv.swap 0 (f.symm (fusionUnitClass ℂ))).trans f
    rcases rules_subcategory_three rank S e (by simp [e]) with t | t
    · exact law .pointed e t (by decide)
    · exact law .repS3 e t (by decide)
  rw [Nat.card_eq_fintype_card] at two
  let := Fintype.one_lt_card_iff_nontrivial.mp two
  obtain ⟨j,hj⟩ := exists_ne (⟨fusionUnitClass ℂ,Q.unit⟩ : Q.Label)
  let i := S.simpleEquiv j.val
  have v : IsTensorInvertible j.val.rep := j.property
  refine ⟨i.val,fun he => hj (Subtype.ext (S.simpleEquiv.injective ?_)),
    (v.map S.property.ι).of_iso (S.underlyingRepIso j.val).symm,i.property⟩
  exact Subtype.ext (he.trans S.unit_label.symm)

/-- A degenerate, nonintegral rank-five braided category contains a
nontrivial transparent invertible simple. -/
theorem transparent_line (deg : ¬ IsMugerNondegenerate C)
    (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    ∃ i : I, i ≠ U ∧ (P).mem i ∧ (Z).mem i := by
  have lo : 1 < Fintype.card (Z).Label := by
    by_contra! small
    have one := Fintype.card_le_one_iff_subsingleton.mp small
    exact deg ((isMugerNondegenerate_iff_centralizer_top ℂ).mpr (le_antisymm
      (fun i hi => congrArg Subtype.val
        (one.elim (⟨i,hi⟩ : (Z).Label) ⟨_,(Z).unit⟩)) (Z).trivial_le))
  have proper : (Z) ≠ ⊤ := by
    intro top
    have tr : ∀ X Y : C, Centralizes X Y := by
      intro X Y
      have a : (Z).property X := by rw [top,property_top]; exact True.intro
      rw [centralizer,centralizerClasses_property,property_top] at a
      exact a Y True.intro
    let : SymmetricCategory C := { symmetry := tr }
    exact ni integral_of_symmetric
  have hi := (Z).rank_lt_of_ne_top proper
  rw [Nat.card_congr (Z).simpleEquiv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,rank] at hi
  by_cases four : Fintype.card (Z).Label = 4
  · obtain ⟨x,mem⟩ := near_of_four rank Z four
    have near : IsNearIntegralAt ℂ x := ⟨_,mem⟩
    have weak : IsWeaklyIntegralFusion (C := C) ℂ := by
      by_contra irr
      exact (by decide : (5:ℕ) ≠ 2) (rank.symm.trans (near.irrational_rank irr))
    rw [centralizer,property_top] at mem
    exact (ni (near.integral_of_central (fun i => (mem i).mpr) weak)).elim
  apply small_subcategory_line rank Z
  rw [Nat.card_congr (Z).simpleEquiv,Nat.card_eq_fintype_card]
  omega

section Standard
variable {A : Type 1} [Category.{0} A] [BraidedFusionCategory ℂ A]
    [Fintype (SimpleClass A)]
local notation "V" => invertibles ℂ A
local notation "T" => (⊤ : ClosedSimpleClasses ℂ A).centralizer

omit rank in
/-- Nonintegral degenerate braided fusion rules of rank five must have
two transparent invertibles acting by two transpositions and a fixed point. -/
theorem mixed_of_nonintegral (r : Fintype.card (SimpleClass A) = 5)
    (deg : ¬ IsMugerNondegenerate A) (ni : ¬ IsIntegralFusion (C := A) ℂ) :
    Nonempty (MixedInvolution A) := by
  obtain ⟨x,ne,hx,tx⟩ := transparent_line r deg ni
  let p := Fintype.card (V).Label
  have low : 1 < p := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    exact ⟨⟨x,hx⟩,⟨_,(V).unit⟩,fun e => ne (congrArg Subtype.val e)⟩
  have high : p < 5 := by
    have proper : (V) ≠ ⊤ := fun top => ni (integral_of_pointed ℂ fun X _ =>
      (show IsTensorInvertible (SimpleClass.of X).rep from
        (show (V).mem (SimpleClass.of X) by rw [top]; exact True.intro)).of_iso (SimpleClass.repOfIso X))
    have h := (V).rank_lt_of_ne_top proper
    rw [Nat.card_congr (V).simpleEquiv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,r] at h
    exact h
  have notfour : p ≠ 4 := fun four => ni (integral_of_four_invertibles r four)
  have prime : p.Prime := by interval_cases p <;> first | decide | contradiction
  have dim : (V).fpDim = p := by
    rw [fpDim_eq_card_of_invertible ℂ (V) (fun _ h => h)]
    unfold p Label
    rw [Fintype.card_subtype]
  have central : (V) ≤ T := by
    rcases trivial_or_top_of_prime prime le_rfl dim
        (inf_le_left : (V) ⊓ T ≤ (V)) with trivial | eq
    · have h : ((V) ⊓ T).mem x := ⟨hx,tx⟩
      rw [trivial] at h
      exact (ne h).elim
    exact inf_eq_left.mp eq
  have move : ∃ i : SimpleClass A, ¬ IsTensorInvertible i.rep ∧ ¬ (V) ≤ leftStabilizer ℂ i.rep := by
    by_contra! fix
    exact ni (integral_of_prime_invertibles prime dim central fix).1
  obtain ⟨y,yn,ym⟩ := move
  have eq : p = 2 := by
    by_contra ne
    exact ym (fixes_of_small_complement prime dim (by omega) y yn)
  exact MixedInvolution.of_move r (by rw [dim,eq]; norm_num) central y yn ym

end Standard
end CatLib.RankFive
