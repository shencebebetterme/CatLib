/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:57:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DegreeRelation
public import CatLib.FusionCategory.Grading.AmbientConstituents
public import CatLib.FusionCategory.GradedComponents

/-! # Group gradings transported along tensor functors

The source degrees over the target unit form a subgroup. Each simple
constituent has precisely a coset of possible source degrees. For a
dominant tensor functor and a faithful source grading the subgroup is
normal and the quotient grading is faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]

namespace FusionGrading
variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

theorem mul_degree_of_hom {i j l : SimpleClass C} (h : ∃ f : l.rep ⟶ i.rep ⊗ j.rep, f ≠ 0) :
    γ.degree l = γ.degree i * γ.degree j :=
  γ.mul_degree i j l ((fusion_coeff_ne_zero_iff k i j l).mpr h)

theorem degree_rightDual (i : SimpleClass C) :
    γ.degree (fusionDualClass k i) = (γ.degree i)⁻¹ :=
  eq_inv_of_mul_eq_one_right
    ((γ.mul_degree_of_hom (DegreeRelation.unit_in_product k i)).symm.trans γ.degree_unit)

variable (R : TensorRelation k C D)

def degrees : DegreeRelation k D (Additive G) where
  grade x a := ∃ i, R.occurs i x ∧ γ.degree i = a.toMul
  unit := ⟨_, R.unit, γ.degree_unit⟩
  dual := by
    rintro x a ⟨i,h,t⟩
    exact ⟨_,R.dual h,(γ.degree_rightDual i).trans (congrArg Inv.inv t)⟩
  mul := by
    rintro x y z a b ⟨i,r,u⟩ ⟨j,s,v⟩ h
    obtain ⟨l,q,w⟩ := R.mul r s h
    exact ⟨l,q,(γ.mul_degree_of_hom w).trans (congrArg₂ (· * ·) u v)⟩

/-- Degrees lost on passage to the target. -/
def degreeKernel : Subgroup G where
  carrier := {a | (γ.degrees R).grade (fusionUnitClass k) (Additive.ofMul a)}
  one_mem' := (γ.degrees R).unit
  mul_mem' {a b} := (γ.degrees R).kernel.add_mem (x := Additive.ofMul a) (y := Additive.ofMul b)
  inv_mem' {a} := (γ.degrees R).kernel.neg_mem (x := Additive.ofMul a)

theorem mem_degreeKernel (a : G) :
    a ∈ γ.degreeKernel R ↔ ∃ i, R.occurs i (fusionUnitClass k) ∧ γ.degree i = a := Iff.rfl

/-- A fibre over a simple is an entire coset, including all its lifts. -/
theorem degrees_iff {i : SimpleClass C} {x : SimpleClass D} (r : R.occurs i x) (b : G) :
    (∃ j, R.occurs j x ∧ γ.degree j = b) ↔
      (γ.degree i)⁻¹ * b ∈ γ.degreeKernel R :=
  (γ.degrees R).grade_iff_neg_add_mem (x := x) (a := Additive.ofMul (γ.degree i))
    ⟨i,r,rfl⟩ (Additive.ofMul b)

/-- The kernel is normal as soon as every degree has a nonempty image.
A faithful source grading and an ordinary tensor functor suffice. -/
theorem degreeKernel_normal (hf : γ.IsFaithful)
    (total : ∀ i, ∃ x, R.occurs i x) : (γ.degreeKernel R).Normal := by
  constructor
  intro b hb a
  obtain ⟨i,rfl⟩ := hf a
  obtain ⟨x,r⟩ := total i
  exact (γ.degrees R).conj_mem (x := x)
    (a := Additive.ofMul (γ.degree i)) (b := Additive.ofMul b) ⟨i,r,rfl⟩ hb

variable [Fintype (SimpleClass D)]
local notation "H" => γ.degreeKernel R

section
variable [(γ.degreeKernel R).Normal] (surj : ∀ x, ∃ i, R.occurs i x)
local notation "π" => QuotientGroup.mk' (γ.degreeKernel R)

omit [Fintype (SimpleClass D)] in
theorem same_coset {x : SimpleClass D} {i j : SimpleClass C}
    (r : R.occurs i x) (s : R.occurs j x) : (π) (γ.degree i) = (π) (γ.degree j) :=
  QuotientGroup.eq.mpr ((γ.degrees_iff R r _).mp ⟨j,s,rfl⟩)

/-- The grading of the target by the source group modulo unit lifts. -/
def inducedGrading : FusionGrading k D (G ⧸ H) where
  degree x := (π) (γ.degree (surj x).choose)
  mul_degree x y z nz := by
    obtain ⟨l,t,w⟩ := R.mul (surj x).choose_spec (surj y).choose_spec
      ((fusion_coeff_ne_zero_iff k x y z).mp nz)
    exact (γ.same_coset R (surj z).choose_spec t).trans
      (by rw [γ.mul_degree_of_hom w,map_mul])

theorem induced_degree {i : SimpleClass C} {x : SimpleClass D} (r : R.occurs i x) :
    (γ.inducedGrading R surj).degree x = (π) (γ.degree i) :=
  γ.same_coset R (surj x).choose_spec r

/-- A target simple occurs over exactly its whole quotient class. -/
theorem induced_degree_iff (x : SimpleClass D) (g : G) :
    (γ.inducedGrading R surj).degree x = (π) g ↔ ∃ i, R.occurs i x ∧ γ.degree i = g := by
  rw [γ.induced_degree R surj (surj x).choose_spec,γ.degrees_iff R (surj x).choose_spec]
  exact QuotientGroup.eq

theorem induced_faithful (hf : γ.IsFaithful) (total : ∀ i, ∃ x, R.occurs i x) :
    (γ.inducedGrading R surj).IsFaithful := by
  intro g
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (H) g
  obtain ⟨i,rfl⟩ := hf a
  obtain ⟨x,r⟩ := total i
  exact ⟨x,γ.induced_degree R surj r⟩

/-- Each target homogeneous subcategory is the image of any source
component lying above its degree. -/
theorem induced_component (g : G) :
    (γ.inducedGrading R surj).component k D ((π) g) = R.image (γ.component k C g) := by
  funext X
  apply propext
  constructor
  · intro h x hx
    obtain ⟨i,r,t⟩ := (γ.induced_degree_iff R surj x g).mp (h x hx)
    exact ⟨i,(γ.component_simple_rep g i).mpr t,r⟩
  · intro h x hx
    obtain ⟨i,t,r⟩ := h x hx
    exact (γ.induced_degree_iff R surj x g).mpr ⟨i,r,(γ.component_simple_rep g i).mp t⟩

omit [(γ.degreeKernel R).Normal] in
/-- Maps of grading groups compatible with all constituents kill the
degrees of the unit lifts. -/
theorem degreeKernel_le_ker {L : Type*} [Group L] (δ : FusionGrading k D L) (p : G →* L)
    (h : ∀ i x, R.occurs i x → δ.degree x = p (γ.degree i)) :
    γ.degreeKernel R ≤ p.ker := by
  rintro _ ⟨i,r,rfl⟩
  exact (h i _ r).symm.trans δ.degree_unit

/-- The induced grading is universal among target gradings compatible
with the source grading on simple constituents. -/
theorem induced_universal {L : Type*} [Group L] (δ : FusionGrading k D L) (p : G →* L)
    (h : ∀ i x, R.occurs i x → δ.degree x = p (γ.degree i)) :
    ∃! q : G ⧸ H →* L, q.comp (π) = p ∧
      ∀ x, q ((γ.inducedGrading R surj).degree x) = δ.degree x := by
  let u := γ.degreeKernel_le_ker R δ p h
  refine ⟨QuotientGroup.lift (H) p u, ⟨rfl,?_⟩,?_⟩
  · intro x
    rw [γ.induced_degree R surj (surj x).choose_spec]
    exact (QuotientGroup.lift_mk' (H) u _).trans (h _ _ (surj x).choose_spec).symm
  · intro q hq
    apply MonoidHom.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (H) x
    exact (DFunLike.congr_fun hq.1 g).trans (QuotientGroup.lift_mk' (H) u g).symm

end

variable (F : C ⥤ D) [F.Additive] [F.Monoidal]

omit [Fintype (SimpleClass D)] in
theorem degreeKernel_normal_of_functor (hf : γ.IsFaithful) :
    (γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation).Normal :=
  γ.degreeKernel_normal _ hf (TensorConstituents.exists_target k F)

/-- Every dominant tensor functor sends the components of a faithful
grading onto the components of the quotient grading. -/
theorem induced_of_dominant (hf : γ.IsFaithful) (dom : IsDominant F) :
    let T := (TensorConstituents.ofFunctor k F).toTensorRelation
    letI := γ.degreeKernel_normal_of_functor F hf
    ∃ δ : FusionGrading k D (G ⧸ γ.degreeKernel T), δ.IsFaithful ∧
      ∀ g : G, δ.component k D (QuotientGroup.mk' _ g) = T.image (γ.component k C g) := by
  let T := (TensorConstituents.ofFunctor k F).toTensorRelation
  let := γ.degreeKernel_normal_of_functor F hf
  let s := TensorConstituents.surjective_of_dominant k F dom
  exact ⟨γ.inducedGrading T s,γ.induced_faithful T s hf
    (TensorConstituents.exists_target k F),γ.induced_component T s⟩

end FusionGrading
end CatLib
