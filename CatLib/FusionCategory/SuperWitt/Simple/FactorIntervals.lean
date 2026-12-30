/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:01:56 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryIntervals
public import CatLib.FusionCategory.SuperWitt.Simple.FactorLattice

/-! # Restricting the factor lattice to any fusion subcategory

Let `E` be the Müger center of a slightly degenerate braided fusion
category without nontrivial Tannakian subcategories. For a fusion
subcategory `S`, joining with `E` and then intersecting with `S`
transports the lattice of factors to the interval from the intrinsic
center of `S` to `S`. If `S` does not contain the odd line, this is the
whole lattice of subcategories of `S`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}

/-- Adjoining the transparent center only adds its own pointed objects. -/
theorem pointed_sup_center (S : Sub) : (S ⊔ E) ⊓ P = S ⊓ P ⊔ E := by
  rw [inf_comm,sup_comm S,inf_sup_of_le _ _ _ (center_le_pointed X),sup_comm,inf_comm]

theorem restrict_factor (t : T ∈ factors X (S ⊔ E)) :
    S ⊓ T ⊔ E = T := by
  obtain ⟨a,b⟩ := (mem_factors X).mp t
  exact intervalOrder_extend a.center b

/-- Intersections with distinct factors occurring in the saturation
remain distinct. -/
theorem restrict_factor_injective (S : Sub) :
    Set.InjOn (fun T => S ⊓ T) (↑(factors X (S ⊔ E)) : Set (Sub)) := by
  intro T t U u e
  exact (restrict_factor X t).symm.trans
    ((congrArg (· ⊔ E) e).trans (restrict_factor X u))

theorem restrict_factor_nonpointed (t : T ∈ factors X (S ⊔ E)) : ¬ S ⊓ T ≤ P := by
  intro p
  apply ((mem_factors X).mp t).1.nonpointed
  exact (restrict_factor X t).ge.trans (sup_le p (center_le_pointed X))

/-- A restricted factor covers the intrinsic center. -/
theorem restrict_factor_simple (t : T ∈ factors X (S ⊔ E))
    (U : Sub) (a : S ⊓ E ≤ U) (b : U ≤ S ⊓ T) : U = S ⊓ E ∨ U = S ⊓ T := by
  have f := ((mem_factors X).mp t).1
  have eq := intervalOrder_restrict a (b.trans inf_le_left)
  rcases f.simple (U ⊔ E) le_sup_right (sup_le (b.trans inf_le_right) f.center) with e|e
  · exact Or.inl (eq.symm.trans (congrArg (S ⊓ ·) e))
  · exact Or.inr (eq.symm.trans (congrArg (S ⊓ ·) e))

/-- Recognition and uniqueness of the nonpointed factors inside `S`.
The factor of the ambient category is the saturation `R ⊔ E`. -/
theorem restricted_factor_iff {R : Sub} (a : S ⊓ E ≤ R) (b : R ≤ S) :
    (¬ R ≤ P ∧ ∀ U : Sub, S ⊓ E ≤ U → U ≤ R → U = S ⊓ E ∨ U = R) ↔
      ∃! T, T ∈ factors X (S ⊔ E) ∧ S ⊓ T = R := by
  constructor
  · rintro ⟨np,simple⟩
    have l := sup_le_sup_right b (E)
    have t : SSimple (R ⊔ E) := by
      refine ⟨le_sup_right,fun p => np (le_sup_left.trans p),?_⟩
      intro U u v
      have e := intervalOrder_extend u (v.trans l)
      have h : S ⊓ U ≤ R :=
        (inf_le_inf_left S v).trans_eq (intervalOrder_restrict a b)
      rcases simple (S ⊓ U) (inf_le_inf_left S u) h with r|r
      · exact Or.inl (e.symm.trans (by rw [r,sup_eq_right.mpr inf_le_right]))
      · exact Or.inr (e.symm.trans (by rw [r]))
    refine ⟨R ⊔ E,⟨(mem_factors X).mpr ⟨t,l⟩,intervalOrder_restrict a b⟩,?_⟩
    rintro U ⟨u,rfl⟩
    exact (restrict_factor X u).symm
  · rintro ⟨T,⟨t,rfl⟩,_⟩
    exact ⟨restrict_factor_nonpointed X t,restrict_factor_simple X t⟩

theorem restrict_factor_centralizer (t : T ∈ factors X (S ⊔ E)) :
    (S ⊓ T).centralizer = T.centralizer := by
  rw [← centralizer_sup_mugerCenter,restrict_factor X t]

private theorem restrict_factor_step {S R T : Sub}
    (l : R ≤ S ⊔ E) (t : SSimple T) (b : T ≤ R) :
    S ⊓ R ⊓ E ≤ S ⊓ T ∧ S ⊓ T ≤ S ⊓ R ∧
      S ⊓ R ⊓ (S ⊓ T).centralizer = S ⊓ (R ⊓ T.centralizer) := by
  refine ⟨le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans t.center),
    inf_le_inf_left _ b,?_⟩
  rw [restrict_factor_centralizer X ((mem_factors X).mpr ⟨t,b.trans l⟩),inf_assoc]

variable (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)
include nt

/-- Removing a factor in the original category removes precisely its
s-simple saturation in the factor lattice over `sVec`. -/
theorem factors_remove (t : T ∈ factors X (S ⊔ E)) :
    factors X (S ⊓ (S ⊓ T).centralizer ⊔ E) = (factors X (S ⊔ E)).erase T := by
  rw [restrict_factor_centralizer X t,← factors_complement X nt ((mem_factors X).mp t).1]
  congr 1
  rw [sup_comm (S ⊓ T.centralizer),inf_comm S,sup_comm S,inf_comm (E ⊔ S),
    inf_sup_of_le _ _ _ (centralizer_antitone le_top)]

/-- Every fusion subcategory has precisely the transparent objects
inherited from the ambient category. -/
theorem meet_inherited (S : Sub) : S ⊓ S.centralizer = S ⊓ E := by
  have m := meet X (show E ≤ S ⊔ E from le_sup_right) nt
  rw [centralizer_sup_mugerCenter] at m
  exact le_antisymm (le_inf inf_le_left ((inf_le_inf_right _ le_sup_left).trans_eq m))
    (inf_le_inf_left _ (centralizer_antitone le_top))

/-- The pointed part and intersections with the factors of the saturation
generate any fusion subcategory. -/
theorem decompose_subcategory (S : Sub) :
    S ⊓ P ⊔ (factors X (S ⊔ E)).sup (fun T => S ⊓ T) = S := by
  have a : S ⊓ E ≤ S ⊓ P := inf_le_inf_left _ (center_le_pointed X)
  have h (T) (t : T ∈ factors X (S ⊔ E)) : E ≤ T ∧ T ≤ S ⊔ E := by
    obtain ⟨f,l⟩ := (mem_factors X).mp t
    exact ⟨f.center,l⟩
  rw [← intervalOrder_restrict_generators a inf_le_left h,
    ← pointed_sup_center X,(decomposition_inside X nt le_sup_right).1,inf_eq_left.mpr le_sup_left]

/-- Intervals above the intrinsic center have the same two coordinates
as the ambient decomposition. Only the factors of `S ⊔ E` can occur. -/
def factorInterval (S : Sub) : Set.Icc (S ⊓ E) S ≃o
    Set.Icc (S ⊓ E) (S ⊓ P) × Set.Iic (factors X (S ⊔ E)) where
  toFun U := (⟨U.val ⊓ P,le_inf U.property.1 (inf_le_right.trans (center_le_pointed X)),
    inf_le_inf_right _ U.property.2⟩,
    ⟨factors X (U.val ⊔ E),factors_mono X (sup_le_sup_right U.property.2 _)⟩)
  invFun R := ⟨S ⊓ (R.1.val ⊔ E ⊔ R.2.val.sup id),
    inf_le_inf_left _ (le_sup_of_le_left le_sup_right),inf_le_left⟩
  left_inv U := by
    apply Subtype.ext
    change S ⊓ (U.val ⊓ P ⊔ E ⊔ (factors X (U.val ⊔ E)).sup id) = U.val
    rw [← pointed_sup_center X,(decomposition_inside X nt le_sup_right).1]
    exact intervalOrder_restrict U.property.1 U.property.2
  right_inv R := by
    let A := R.1.val ⊔ E ⊔ R.2.val.sup id
    have r : R.1.val ≤ S := R.1.property.2.trans inf_le_left
    have a : A ≤ S ⊔ E := by
      refine sup_le (sup_le (r.trans le_sup_left) le_sup_right)
        (Finset.sup_le fun T t => ?_)
      exact ((mem_factors X).mp (R.2.property t)).2
    have b : E ≤ A := le_sup_of_le_left le_sup_right
    have k := recover_factors X nt (show E ≤ R.1.val ⊔ E from le_sup_right)
      (sup_le (R.1.property.2.trans inf_le_right) (center_le_pointed X))
      (R.2.property.trans (factors_mono X le_top))
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change S ⊓ A ⊓ P = R.1.val
      rw [inf_assoc,show A ⊓ P = _ from k.1]
      exact intervalOrder_restrict R.1.property.1 r
    · change factors X (S ⊓ A ⊔ E) = R.2.val
      rw [intervalOrder_extend b a]
      exact k.2
  map_rel_iff' := by
    intro U V
    change U.val ⊓ P ≤ V.val ⊓ P ∧ factors X (U.val ⊔ E) ≤ factors X (V.val ⊔ E) ↔
      U.val ≤ V.val
    constructor
    · rintro ⟨l,f⟩
      have u : U.val ⊔ E ≤ V.val ⊔ E := by
        conv_lhs => rw [← (decomposition_inside X nt (show E ≤ U.val ⊔ E from le_sup_right)).1]
        rw [pointed_sup_center]
        exact sup_le (sup_le (l.trans (inf_le_left.trans le_sup_left)) le_sup_right)
          (Finset.sup_le fun T t => ((mem_factors X).mp (f t)).2)
      exact (le_inf U.property.2 (le_sup_left.trans u)).trans_eq
        (intervalOrder_restrict V.property.1 V.property.2)
    · exact fun h => ⟨inf_le_inf_right _ h,factors_mono X (sup_le_sup_right h _)⟩

@[simp] theorem factorInterval_pointed (S : Sub) (U : Set.Icc (S ⊓ E) S) :
    (factorInterval X nt S U).1.val = U.val ⊓ P := rfl

@[simp] theorem factorInterval_factors (S : Sub) (U : Set.Icc (S ⊓ E) S) :
    (factorInterval X nt S U).2.val = factors X (U.val ⊔ E) := rfl

@[simp] theorem factorInterval_symm (S : Sub)
    (R : Set.Icc (S ⊓ E) (S ⊓ P) × Set.Iic (factors X (S ⊔ E))) :
    ((factorInterval X nt S).symm R).val =
      R.1.val ⊔ R.2.val.sup (fun T => S ⊓ T) := by
  refine intervalOrder_restrict_generators R.1.property.1
    (R.1.property.2.trans inf_le_left) (fun T t => ?_)
  obtain ⟨f,l⟩ := (mem_factors X).mp (R.2.property t)
  exact ⟨f.center,l⟩

/-- Test a property using the binary splitting rule only inside the
chosen subcategory. Each step splits along a subcategory containing
the intrinsic center of the current piece. -/
theorem iff_restricted_factors (S : Sub) (p : Sub → Prop)
    (step : ∀ {R U}, R ≤ S → R ⊓ E ≤ U → U ≤ R → (p R ↔ p U ∧ p (R ⊓ U.centralizer))) :
    p S ↔ p (S ⊓ P) ∧ ∀ T ∈ factors X (S ⊔ E), p (S ⊓ T) := by
  have e := iff_factors X nt (S := S ⊔ E) (fun R => p (S ⊓ R)) (by
    intro R T l t b
    obtain ⟨d,g,q⟩ := restrict_factor_step X l t b
    rw [← q]
    exact step inf_le_left d g) le_sup_right
  rw [← inf_assoc S (S ⊔ E) (P),inf_eq_left.mpr (show S ≤ S ⊔ E from le_sup_left)] at e
  exact e

/-- The same restriction gives a factorization formula for multiplicative
invariants satisfying a binary splitting rule. -/
@[to_additive]
theorem prod_over_subcategory {A : Type*} [CommMonoid A] (S : Sub) (μ : Sub → A)
    (step : ∀ {R U}, R ≤ S → R ⊓ E ≤ U → U ≤ R → μ U * μ (R ⊓ U.centralizer) = μ R) :
    μ (S ⊓ P) * ∏ T ∈ factors X (S ⊔ E), μ (S ⊓ T) = μ S := by
  have e := prod_over_factors X nt (S := S ⊔ E) (fun R => μ (S ⊓ R)) (by
    intro R T l t b
    obtain ⟨d,g,q⟩ := restrict_factor_step X l t b
    rw [← q]
    exact step inf_le_left d g) le_sup_right
  rw [← inf_assoc S (S ⊔ E) (P),inf_eq_left.mpr (show S ≤ S ⊔ E from le_sup_left)] at e
  exact e

theorem fpDim_subcategory (S : Sub) :
    (S ⊓ P).fpDim * ∏ T ∈ factors X (S ⊔ E), (T.fpDim / 2) = S.fpDim := by
  have e := fpDim_factors X nt (show E ≤ S ⊔ E from le_sup_right)
  rw [pointed_sup_center X] at e
  have a := intervalOrder_scale S E
    ⟨S ⊓ P,inf_le_inf_left _ (center_le_pointed X),inf_le_left⟩
  change (S ⊓ P ⊔ E).fpDim * (S ⊓ E).fpDim = (S ⊓ P).fpDim * (E).fpDim at a
  apply mul_right_cancel₀ (fpDim_pos (E)).ne'
  rw [fpDim_mul_eq_sup_mul_inf S (E),mul_right_comm,← a,mul_right_comm,e]

end CatLib.SuperWitt
