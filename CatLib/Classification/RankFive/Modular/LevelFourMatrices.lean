/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:33:12 +08:00
-/
module

public import CatLib.Classification.RankFive.LevelFourRibbon
public import CatLib.Modular.BalancedEntries

/-! # Joint matrix test for SU(2) at level four

The labeled spinor determines a primitive twenty-fourth root. A sign
specifies the ribbon structure on its braiding. Both enter the standard
dimension and twist formulas. The balancing equations then determine
all the Hopf links in this numbering.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter SlTwo
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

namespace SlTwo.LevelFour

/-- Numerical dimension vector, retaining the independent ribbon sign. -/
def dimensionVector (z s : ℂ) : Weight 4 → ℂ :=
  let x := -(s * Bracket.loop z)
  ![1,x,2,x,1]

/-- Numerical vector of twists in increasing highest weight. -/
def twistVector (z s : ℂ) (i : Weight 4) : ℂ :=
  s ^ i.val * z ^ (i.val * (i.val+2))

private theorem twist_phase (i : Weight 4) :
    twist 4 i = Racah.phase 4 2 ^ (i.val * (i.val+2)) := by
  rw [twist_def,Racah.phase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem signed_twist (s : ℂ) (hs : s ^ 2 = 1) (i : Weight 4) :
    twistScalar ℂ (signedModel s hs).ribbon ((signedModel s hs).labels i) =
      s ^ i.val * twist 4 i :=
  (SU2.data 4).signedTwistScalar s hs i

/-- A model realizing every allowed marked parameter and sign, with all
twists computed simultaneously. -/
theorem model_for_entries {z s : ℂ} (hz : IsPrimitiveRoot z 24) (hs : s ^ 2 = 1) :
    ∃ P : RibbonModel, bracket P.labels (rule P.toRealization) = z ∧
      ribbonSign P.labels (rule P.toRealization) P.ribbon = s ∧
      ∀ i, twistScalar ℂ P.ribbon (P.labels i) = twistVector z s i := by
  have hp : IsPrimitiveRoot (Racah.phase 4 2) 24 := by
    rw [← standard_bracket]
    exact bracket_primitive _ _
  obtain ⟨σ,hσ⟩ := hp.exists_aut hz
  let p := signedModel s hs
  let a := σ.toRingEquiv
  have ha : a (Racah.phase 4 2) = z := hσ
  have fixed : a s = s := by
    rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  refine ⟨p.conjugate a,?_,?_,?_⟩
  · exact (markedInvariant_conjugate p.toBraidedRealization a).trans
      ((congrArg a standard_bracket).trans ha)
  · exact (congrArg Prod.snd (ribbonInvariant_conjugate p a)).trans
      (congrArg Prod.snd (signedModel_invariant s hs))
  · intro i
    rw [p.conjugate_twistScalar]
    dsimp only [p]
    rw [signed_twist,twist_phase,map_mul,map_pow,map_pow,ha,fixed]
    rfl

section Match
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4) (r : RibbonStructure C)

/-- Formula for every twist in an arbitrary realization with this marking. -/
theorem twistVector_eq (i : Weight 4) :
    twistScalar ℂ r (e i) = twistVector (bracket e he) (ribbonSign e he r) i := by
  obtain ⟨P,ha,hs,ht⟩ := model_for_entries (bracket_primitive e he) (ribbonSign_sq e he r)
  obtain ⟨E,w,t⟩ := ribbon_of_matched e he P.labels (rule P.toRealization) r P.ribbon
    ha.symm hs.symm
  exact ((RibbonStructure.map_at_simple_iff r P.ribbon E (w i).some).mp (t _)).trans (ht i)

theorem dimensionVector_eq (i : Weight 4) :
    ribbonSimpleDimension r (e i) = dimensionVector (bracket e he) (ribbonSign e he r) i := by
  rw [ribbon_dimensions e he r i,loop_bracket]
  rfl

end Match
end SlTwo.LevelFour

namespace ModularDatum
open SlTwo.LevelFour
variable {I : Type*} {e : Fin 5 ≃ I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- The two spinor powers determine the bracket multiplied by the
ribbon sign. The exponents are three and eight, with 3 × 3 − 8 = 1. -/
def spinParameter (e : Fin 5 ≃ I) (T : I → ℂ) : ℂ :=
  ((T (e 1))⁻¹)^3 / (T (e 2))⁻¹

/-- The sign is recovered by dividing the spinor dimension by the
negative of the loop. This denominator is nonzero for any realization. -/
def spinSign (e : Fin 5 ≃ I) (S : Matrix I I ℂ) (T : I → ℂ) : ℂ :=
  -S (e 0) (e 1) / Bracket.loop (spinParameter e T)

/-- A numerical certificate for the raw pair in level-four order.
The only choice to be made is the numbering of the input labels. -/
def LevelFourEntries (e : Fin 5 ≃ I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop :=
  let s := spinSign e S T
  let z := s * spinParameter e T
  IsPrimitiveRoot z 24 ∧ s ^ 2 = 1 ∧
    BalancedEntries (table 4) e S T (dimensionVector z s) (twistVector z s)

private theorem signed_bracket_eq {s z : ℂ} (hs : s ^ 2 = 1) (hz : z ≠ 0) :
    twistVector z s 1 ^ 3 / twistVector z s 2 = s * z := by
  change (s ^ 1 * z ^ 3) ^ 3 / (s ^ 2 * z ^ 8) = s * z
  rw [hs,one_mul,pow_one,div_eq_iff (pow_ne_zero _ hz),mul_pow,
    show s ^ 3 = s from by rw [pow_succ,hs,one_mul]]
  ring

/-- Three entries determine both coordinates in a fixed numbering.
The dimension of the first spinor distinguishes the two signs in the
bracket recovered from the twists. -/
theorem LevelFourEntries.coordinates {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (p : Weight 4 ≃ SimpleClass C)
    (tab : categoryTable ℂ p = table 4)
    (hs : r.sMatrix ℂ (p 0) (p 1) = S (e 0) (e 1))
    (ht₁ : twistScalar ℂ r (p 1) = (T (e 1))⁻¹)
    (ht₂ : twistScalar ℂ r (p 2) = (T (e 2))⁻¹) :
    spinSign e S T = ribbonSign p tab r ∧
      spinSign e S T * spinParameter e T = bracket p tab := by
  let z := bracket _ tab
  let s := ribbonSign _ tab r
  have sq : s ^ 2 = 1 := ribbonSign_sq _ tab r
  have hz : IsPrimitiveRoot z 24 := bracket_primitive _ tab
  have a₁ := ht₁.symm.trans (twistVector_eq p tab r 1)
  have a₂ := ht₂.symm.trans (twistVector_eq p tab r 2)
  have q : spinParameter e T = s * z := by
    rw [spinParameter,a₁,a₂,signed_bracket_eq sq (hz.ne_zero (by decide))]
  have l : Bracket.loop (s * z) = loop _ tab := by
    rw [loop_bracket]
    change Bracket.loop (s * z) = Bracket.loop z
    rcases sq_eq_one_iff.mp sq with a|a <;> simp [a,Bracket.loop]
  have a : S (e 0) (e 1) = -(s * loop _ tab) := by
    have hu : p 0 = fusionUnitClass ℂ := ((table_laws 4).simple_labels ℂ _ tab).1
    rw [← hs,hu,sMatrix_vacuum_over]
    exact ribbon_dimensions _ tab r 1
  have b : spinSign e S T = s := by
    have nz : loop _ tab ≠ 0 := by
      intro h
      have h₃ := loop_sq _ tab
      rw [h] at h₃
      norm_num at h₃
    rw [spinSign,q,l,a,neg_neg,mul_div_cancel_right₀ _ nz]
  exact ⟨b,by rw [b,q,← mul_assoc,← pow_two,sq,one_mul]⟩

theorem LevelFourEntries.of_table {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (f : I ≃ SimpleClass C)
    (tab : categoryTable ℂ (e.trans f) = table 4)
    (hs : ∀ i j, r.sMatrix ℂ (f i) (f j) = S i j)
    (ht : ∀ i, twistScalar ℂ r (f i) = (T i)⁻¹) :
    LevelFourEntries e S T := by
  obtain ⟨a,b⟩ := LevelFourEntries.coordinates (e := e) (S := S) (T := T)
    r _ tab (hs _ _) (ht _) (ht _)
  unfold LevelFourEntries
  dsimp only
  rw [b,a]
  exact ⟨bracket_primitive _ tab,ribbonSign_sq _ tab r,BalancedEntries.of_table r f tab
    (dimensionVector_eq _ tab r) (twistVector_eq _ tab r) hs ht⟩

variable [Fintype I] [DecidableEq I]

theorem LevelFourEntries.realizes (h : LevelFourEntries e S T) :
    JointRealizable (e 0) S T ∧
      ∀ i j m, matrixMultiplicity (e 0) S (e i) (e j) (e m) = (table 4 i j m : ℂ) := by
  let s := spinSign e S T
  let z := s * spinParameter e T
  obtain ⟨hz,hs,h⟩ := h
  obtain ⟨P,ha,hb,ht⟩ := model_for_entries (s := s) (z := z) hz hs
  let := BraidedFusionCategory.ofExisting ℂ P.C
  refine h.realizes (table_laws 4) P.ribbon (prime P.labels (rule P.toRealization) P.ribbon).1
    P.labels (rule P.toRealization) ?_ ht
  intro i
  rw [dimensionVector_eq _ (rule P.toRealization),ha,hb]

/-- The test detects every marked model of the given fusion rule,
using multiplicities computed from the proposed first matrix. -/
theorem jointRealizable_levelFour_iff :
    (JointRealizable (e 0) S T ∧
      ∀ i j m, matrixMultiplicity (e 0) S (e i) (e j) (e m) = (table 4 i j m : ℂ)) ↔
    LevelFourEntries e S T := by
  refine ⟨?_,LevelFourEntries.realizes⟩
  rintro ⟨⟨C,c,b,r,f,hm,hu,hs,ht⟩,hN⟩
  exact LevelFourEntries.of_table r f ((matrixMultiplicity_iff_table r hm f hu hs e _).mp hN) hs ht

end ModularDatum

/-- In standard level-four order the entries S₀₁ and the twists at
weights one and two suffice to lift the prescribed numbering. -/
theorem SlTwo.LevelFour.ribbon_of_three_entries
    {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] (p : Weight 4 ≃ SimpleClass C)
    (hp : categoryTable ℂ p = table 4) (q : Weight 4 ≃ SimpleClass D)
    (hq : categoryTable ℂ q = table 4) (r : RibbonStructure C) (s : RibbonStructure D)
    (a : r.sMatrix ℂ (p 0) (p 1) = s.sMatrix ℂ (q 0) (q 1))
    (t₁ : twistScalar ℂ r (p 1) = twistScalar ℂ s (q 1))
    (t₂ : twistScalar ℂ r (p 2) = twistScalar ℂ s (q 2)) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      (∀ i, Nonempty (E.equiv.functor.obj (p i).rep ≅ (q i).rep)) ∧
      TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ := by
  let T (i : SimpleClass C) := (twistScalar ℂ r i)⁻¹
  have src := ModularDatum.LevelFourEntries.coordinates (e := p) (S := r.sMatrix ℂ)
    (T := T) r p hp rfl (inv_inv _).symm (inv_inv _).symm
  have tgt := ModularDatum.LevelFourEntries.coordinates (e := p) (S := r.sMatrix ℂ)
    (T := T) s q hq a.symm (t₁.symm.trans (inv_inv _).symm) (t₂.symm.trans (inv_inv _).symm)
  exact ribbon_of_matched p hp q hq r s (src.2.symm.trans tgt.2) (src.1.symm.trans tgt.1)

end CatLib
