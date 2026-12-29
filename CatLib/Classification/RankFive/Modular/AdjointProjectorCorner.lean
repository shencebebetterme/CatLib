/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:28:15 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointProjectorTrace
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
import Mathlib.Tactic.LinearCombination

/-! # Recovering a compression from its trace and unit coefficient

A retract with two-dimensional endomorphism space, containing a copy of
the unit, admits a basis of the identity and the unit projector when its
pivotal dimension differs from one. If the unit has multiplicity one in
the ambient object, the same two coefficients determine the compression
of an endomorphism to the retract, independently of all splittings.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A T : C}

/-- The unit lies in the retract on both the inclusion and projection sides. -/
theorem retract_fixes_unit (r : Retract A T) (u : Retract (𝟙_ C) T)
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (t : Module.finrank ℂ (𝟙_ C ⟶ T) = 1) :
    u.i ≫ r.r ≫ r.i = u.i ∧ r.r ≫ r.i ≫ u.r = u.r := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨w⟩ : Nonempty (Retract (𝟙_ C) A) :=
    ((IsMultifusionCategory.semisimple (k := ℂ) A).retract_iff_finrank_pos ℂ).mpr
      (by rw [a]; decide)
  have hi : (w.trans r).i ≠ 0 := fun h =>
    id_nonzero _ (by rw [← (w.trans r).retract,h,Limits.zero_comp])
  have hr : (w.trans r).r ≠ 0 := fun h =>
    id_nonzero _ (by rw [← (w.trans r).retract,h,Limits.comp_zero])
  have t' := (simple_hom_finrank_swap ℂ (𝟙_ C) T).symm.trans t
  obtain ⟨x,hx⟩ := exists_smul_eq_of_finrank_eq_one t hi u.i
  obtain ⟨y,hy⟩ := exists_smul_eq_of_finrank_eq_one t' hr u.r
  rw [← hx,← hy,Retract.trans_i,Retract.trans_r]
  simp only [Linear.smul_comp,Linear.comp_smul,Category.assoc,r.retract_assoc,and_self]

variable (p : PivotalStructure C)

private theorem unit_component (w : Retract (𝟙_ C) A) (a b : ℂ) :
    pivotalScalarTrace ℂ p _ (w.i ≫ (a • 𝟙 A + b • (w.r ≫ w.i)) ≫ w.r) =
      a + b := by
  simp only [Preadditive.add_comp,Preadditive.comp_add,Linear.smul_comp,Linear.comp_smul,
    Category.assoc,Category.id_comp,w.retract_assoc,w.retract,map_add,map_smul,
    pivotalScalarTrace_id,pivotalDimension_unit,smul_eq_mul,mul_one]

private theorem corner_span (w : Retract (𝟙_ C) A)
    (dim : Module.finrank ℂ (A ⟶ A) = 2) (ne : pivotalDimension ℂ p A ≠ 1) (f : A ⟶ A) :
    ∃ a b : ℂ, f = a • 𝟙 A + b • (w.r ≫ w.i) := by
  have lin : LinearIndependent ℂ ![𝟙 A,w.r ≫ w.i] := by
    apply linearIndependent_fin2.mpr
    constructor
    · change w.r ≫ w.i ≠ 0
      intro h
      have t := pivotalScalarTrace_retract ℂ p w
      rw [h,map_zero,pivotalDimension_unit] at t
      exact zero_ne_one t
    · intro c
      change c • (w.r ≫ w.i) ≠ 𝟙 A
      intro h
      have t := unit_component p w 0 c
      rw [zero_smul,zero_add,h,Category.id_comp,w.retract,pivotalScalarTrace_id,
        pivotalDimension_unit,zero_add] at t
      apply ne
      rw [← pivotalScalarTrace_id ℂ p A,← h,map_smul,pivotalScalarTrace_retract,pivotalDimension_unit,← t,
        one_smul]
  have top := lin.span_eq_top_of_card_eq_finrank' (by rw [dim,Fintype.card_fin])
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,
    Set.singleton_union] at top
  exact (Submodule.mem_span_pair.mp (show f ∈ Submodule.span ℂ {𝟙 A,w.r ≫ w.i} by
    rw [top]; trivial)).imp fun _ h => h.imp fun _ e => e.symm

private theorem corner_formula {d : ℂ} (d₁ : d ≠ 1) (d₂ : d ≠ -1)
    (w : Retract (𝟙_ C) A) (dim : Module.finrank ℂ (A ⟶ A) = 2)
    (hA : pivotalDimension ℂ p A = d ^ 2) (f : A ⟶ A)
    (one : w.i ≫ f ≫ w.r = 𝟙 _) (tr : pivotalScalarTrace ℂ p _ f = d) :
    f = (d+1)⁻¹ • 𝟙 A + (1-(d+1)⁻¹) • (w.r ≫ w.i) := by
  obtain ⟨a,b,e⟩ := corner_span p w dim (hA ▸ by
    exact mt sq_eq_one_iff.mp (not_or.mpr ⟨d₁,d₂⟩)) f
  have h := unit_component p w a b
  rw [← e,one,pivotalScalarTrace_id,pivotalDimension_unit] at h
  rw [e,map_add,map_smul,map_smul,pivotalScalarTrace_id,hA,pivotalScalarTrace_retract,pivotalDimension_unit,
    smul_eq_mul,smul_eq_mul,mul_one] at tr
  have ha : a = (d+1)⁻¹ := by
    rw [← one_div,eq_div_iff (mt add_eq_zero_iff_eq_neg.mp d₂)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr d₁)
    linear_combination tr + h
  have hb : b = 1 - a := by linear_combination -h
  rw [e,hb,ha]

/-- Compression to a two-channel retract. The two coefficients are forced
by a single scalar trace and the action on the tensor unit. -/
theorem projector_corner {d : ℂ} (d₁ : d ≠ 1) (d₂ : d ≠ -1)
    (r : Retract A T) (u : Retract (𝟙_ C) T) (q : T ⟶ T)
    (dim : Module.finrank ℂ (A ⟶ A) = 2) (hA : pivotalDimension ℂ p A = d ^ 2)
    (hi : u.i ≫ r.r ≫ r.i = u.i) (hr : r.r ≫ r.i ≫ u.r = u.r)
    (hq : u.i ≫ q = u.i) (tr : pivotalScalarTrace ℂ p _ ((r.r ≫ r.i) ≫ q) = d) :
    (r.r ≫ r.i) ≫ q ≫ (r.r ≫ r.i) =
      (d+1)⁻¹ • (r.r ≫ r.i) + (1-(d+1)⁻¹) • (u.r ≫ u.i) := by
  let w : Retract (𝟙_ C) A :=
    ⟨u.i ≫ r.r,r.i ≫ u.r,by rw [Category.assoc,hr,u.retract]⟩
  have one : w.i ≫ (r.i ≫ q ≫ r.r) ≫ w.r = 𝟙 _ := by
    change (u.i ≫ r.r) ≫ (r.i ≫ q ≫ r.r) ≫ r.i ≫ u.r = _
    simp only [Category.assoc,hr,reassoc_of% hi,reassoc_of% hq,u.retract]
  have trace : pivotalScalarTrace ℂ p _ (r.i ≫ q ≫ r.r) = d := by
    rw [Category.assoc,pivotalScalarTrace_cyclic,Category.assoc] at tr
    exact tr
  have e := corner_formula p d₁ d₂ w dim hA _ one trace
  have z := congrArg (fun m : A ⟶ A => r.r ≫ m ≫ r.i) e
  simpa only [w,Category.assoc,Preadditive.add_comp,Preadditive.comp_add,Linear.smul_comp,
    Linear.comp_smul,Category.id_comp,hi,reassoc_of% hr] using z

end CatLib.AdjointThreeFour
