/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:04:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedDegrees
public import CatLib.FusionCategory.Grading.AdjointConstituents
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Regular weights of the homogeneous components

For a tensor functor between fusion categories, weight each simple image
multiplicity by the FP dimension of the source simple. On any given
target simple all nonzero homogeneous contributions are equal. This
uses neither dominance nor a finite grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
    (F : C ⥤ D)

/-- Evaluation on a target object of the image of the regular element
of a single homogeneous component. -/
def homWeight (g : G) (Y : D) :=
  weightedRegularHom k F (fun i => if γ.degree i = g then 1 else 0) Y

theorem homWeight_iso (g : G) {X Y : D} (e : X ≅ Y) :
    γ.homWeight F g X = γ.homWeight F g Y :=
  weightedRegularHom_iso k F _ e

theorem homWeight_sum (g : G) (Y : D) :
    γ.homWeight F g Y = ∑ i : SimpleClass C, if γ.degree i = g then
      fusionFPDim k i.rep * (Module.finrank k (F.obj i.rep ⟶ Y) : ℝ) else 0 := by
  simp [homWeight,weightedRegularHom,ite_mul]

theorem homWeight_nonneg (g : G) (Y : D) : 0 ≤ γ.homWeight F g Y := by
  rw [γ.homWeight_sum]
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (fusionFPDim_rep_pos k i).le (Nat.cast_nonneg _)
  · exact le_rfl

theorem homWeight_decompose [Fintype (SimpleClass D)] (g : G) (Y : D) :
    γ.homWeight F g Y = ∑ x : SimpleClass D,
      (Module.finrank k (x.rep ⟶ Y) : ℝ) * γ.homWeight F g x.rep := by
  have d (i : SimpleClass C) : Module.finrank k (F.obj i.rep ⟶ Y) = ∑ x : SimpleClass D,
      Module.finrank k (x.rep ⟶ Y) * Module.finrank k (F.obj i.rep ⟶ x.rep) :=
    hom_finrank_image k (𝟭 D) (F.obj i.rep) Y
  unfold homWeight weightedRegularHom
  simp_rw [d,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [F.Additive] [F.Monoidal]
local notation "R" => TensorConstituents.ofFunctor k F

theorem homWeight_tensor (a : SimpleClass C) (g : G) (Y : D) :
    γ.homWeight F (γ.degree a * g) (F.obj a.rep ⊗ Y) =
      fusionFPDim k a.rep * γ.homWeight F g Y := by
  let := mapExactPairing F a.rep (a.repᘁ : C)
  apply weightedRegularHom_tensor
  intro i j h
  simp only [γ.mul_degree_of_hom h,mul_right_inj]

theorem homWeight_pos_iff (g : G) (x : SimpleClass D) :
    0 < γ.homWeight F g x.rep ↔ ∃ i, (R).occurs i x ∧ γ.degree i = g := by
  rw [γ.homWeight_sum]
  have occ (i : SimpleClass C) : (R).occurs i x ↔
      0 < (Module.finrank k (F.obj i.rep ⟶ x.rep) : ℝ) := by
    rw [← simple_hom_finrank_swap k x.rep,Nat.cast_pos]
    exact TensorConstituents.occurs_iff_coeff_pos k i x
  constructor
  · contrapose!
    intro h
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    split
    next eq =>
      have z : ¬ (R).occurs i x := fun r => h i r eq
      rw [occ] at z
      rw [le_antisymm (not_lt.mp z) (Nat.cast_nonneg _),mul_zero]
    next => rfl
  · rintro ⟨i,r,e⟩
    apply Finset.sum_pos'
    · intro j _
      split
      · exact mul_nonneg (fusionFPDim_rep_pos k j).le (Nat.cast_nonneg _)
      · exact le_rfl
    · refine ⟨i,Finset.mem_univ _,?_⟩
      rw [ite_eq_left e]
      exact mul_pos (fusionFPDim_rep_pos k i) ((occ i).mp r)

theorem one_le_homWeight_unit : 1 ≤ γ.homWeight F 1 (𝟙_ D) := by
  let u := fusionUnitClass (C := C) k
  let v := fusionUnitClass (C := D) k
  have p : 0 < Module.finrank k (F.obj u.rep ⟶ v.rep) := by
    rw [← simple_hom_finrank_swap k v.rep]
    exact (TensorConstituents.occurs_iff_coeff_pos k u v).mp (R).unit
  rw [← γ.homWeight_iso F 1 (fusionUnitClassRepIso k),γ.homWeight_sum]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i : SimpleClass C => if γ.degree i = 1 then
      fusionFPDim k i.rep * (Module.finrank k (F.obj i.rep ⟶ v.rep) : ℝ) else 0)
    (fun i _ => ?_) (Finset.mem_univ u))
  · rw [ite_eq_left γ.degree_unit,fusionFPDim_iso k (fusionUnitClassRepIso k),
      fusionFPDim_unit,one_mul]
    exact_mod_cast p
  · split
    · exact mul_nonneg (fusionFPDim_rep_pos k i).le (Nat.cast_nonneg _)
    · exact le_rfl

theorem homWeight_unit_pos : 0 < γ.homWeight F 1 (𝟙_ D) :=
  lt_of_lt_of_le zero_lt_one (γ.one_le_homWeight_unit F)

omit [F.Additive] [F.Monoidal] in
private theorem saturated_summand {t : ℝ}
    (bd : ∀ (g : G) (x : SimpleClass D), γ.homWeight F g x.rep ≤ t * fusionFPDim k x.rep)
    {g : G} {Y : D} (sat : γ.homWeight F g Y = t * fusionFPDim k Y)
    (x : SimpleClass D) (hx : ∃ f : x.rep ⟶ Y, f ≠ 0) :
    γ.homWeight F g x.rep = t * fusionFPDim k x.rep := by
  let := SimpleClass.fintype k D
  have pos : 0 < (Module.finrank k (x.rep ⟶ Y) : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr hx)
  rw [γ.homWeight_decompose,fusionFPDim_sum_simples,Finset.mul_sum] at sat
  simp_rw [mul_left_comm t (Nat.cast _) _] at sat
  have sub (a : SimpleClass D) (_ : a ∈ Finset.univ) :=
    mul_le_mul_of_nonneg_left (bd g a)
      (show 0 ≤ (Module.finrank k (a.rep ⟶ Y) : ℝ) from Nat.cast_nonneg _)
  exact mul_left_cancel₀ pos.ne' ((Finset.sum_eq_sum_iff_of_le sub).mp sat x (Finset.mem_univ _))

private theorem saturated_tensor {t : ℝ} {g : G} {Y : D}
    (sat : γ.homWeight F g Y = t * fusionFPDim k Y) (a : SimpleClass C) :
    γ.homWeight F (γ.degree a * g) (F.obj a.rep ⊗ Y) =
      t * fusionFPDim k (F.obj a.rep ⊗ Y) := by
  rw [γ.homWeight_tensor,sat,fusionFPDim_tensor,
    fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm,mul_left_comm]

omit [Fintype (SimpleClass C)] in
private theorem contains_unit {a : SimpleClass C} {x : SimpleClass D}
    (r : (R).occurs a x) :
    ∃ f : (fusionUnitClass k).rep ⟶ F.obj (fusionDualClass k a).rep ⊗ x.rep, f ≠ 0 := by
  let := SimpleClass.fintype k D
  have u := DegreeRelation.unit_in_product k (fusionDualClass k x)
  rw [fusionDualClass_involutive k x] at u
  obtain ⟨s,ns⟩ := u
  obtain ⟨f,hf⟩ : ∃ f : (fusionDualClass k x).rep ⟶ F.obj (fusionDualClass k a).rep, f ≠ 0 :=
    (R).dual r
  obtain ⟨g,hg⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
  refine ⟨s ≫ f ▷ x.rep, ?_⟩
  intro z
  apply ns
  simpa [← comp_whiskerRight,hg] using congrArg (fun q => q ≫ g ▷ x.rep) z

/-- Every nonzero homogeneous contribution on a simple is the same
multiple of its dimension. Take a maximal normalized weight, tensor
by a dual to reach the unit, and propagate saturation from the unit. -/
theorem homWeight_on_lift {i : SimpleClass C} {x : SimpleClass D} (r : (R).occurs i x) :
    γ.homWeight F (γ.degree i) x.rep = γ.homWeight F 1 (𝟙_ D) * fusionFPDim k x.rep := by
  let := SimpleClass.fintype k D
  let P := SimpleClass C × SimpleClass D
  let S := Finset.univ.filter fun p : P => (R).occurs p.1 p.2
  let w := fun p : P => γ.homWeight F (γ.degree p.1) p.2.rep / fusionFPDim k p.2.rep
  have mem {a : SimpleClass C} {b : SimpleClass D} (s : (R).occurs a b) : (a,b) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩
  obtain ⟨⟨a,b⟩,m,top⟩ := Finset.exists_max_image S w ⟨_,mem r⟩
  have ab : (R).occurs a b := (Finset.mem_filter.mp m).2
  let t := w (a,b)
  have ht : 0 ≤ t := div_nonneg (γ.homWeight_nonneg F _ _) (fusionFPDim_rep_pos k b).le
  have bd (g : G) (y : SimpleClass D) : γ.homWeight F g y.rep ≤ t * fusionFPDim k y.rep := by
    by_cases p : 0 < γ.homWeight F g y.rep
    · obtain ⟨l,s,rfl⟩ := (γ.homWeight_pos_iff F _ _).mp p
      exact (div_le_iff₀ (fusionFPDim_rep_pos k y)).mp (top _ (mem s))
    · exact le_trans (not_lt.mp p) (mul_nonneg ht (fusionFPDim_rep_pos k y).le)
  have sat : γ.homWeight F (γ.degree a) b.rep = t * fusionFPDim k b.rep :=
    (div_eq_iff (fusionFPDim_rep_pos k b).ne').mp rfl
  have unit : γ.homWeight F 1 (𝟙_ D) = t * fusionFPDim k (𝟙_ D) := by
    have e := γ.saturated_summand F bd (γ.saturated_tensor F sat (fusionDualClass k a))
      (fusionUnitClass k) (contains_unit F ab)
    rw [γ.degree_rightDual,inv_mul_cancel,γ.homWeight_iso F _ (fusionUnitClassRepIso k),
      fusionFPDim_iso k (fusionUnitClassRepIso k)] at e
    exact e
  have up := γ.saturated_tensor F unit i
  rw [mul_one,γ.homWeight_iso F _ (ρ_ _),fusionFPDim_iso k (ρ_ _)] at up
  rw [unit,fusionFPDim_unit,mul_one]
  exact γ.saturated_summand F bd up x r

end CatLib.FusionGrading
