/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:55:06 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.TensorStructure

/-! # Degrees of simple constituents

Simple constituents may have more than one degree. The possible degrees
of the unit form a subgroup and the degrees of every simple are a coset
on either side. Additive notation permits the existing cyclic interface,
with no commutativity assumption.

This generalizes Ce Shen's degree calculations in `Grading.CyclicDegrees`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Possible degrees for the simple objects of a fusion subcategory. -/
structure DegreeRelation (k : Type*) [Field k] [IsAlgClosed k] (D : Type*)
    [Category* D] [FusionCategory k D] (G : Type*) [AddGroup G] where
  grade : SimpleClass D → G → Prop
  unit : grade (fusionUnitClass k) 0
  dual {x a} : grade x a → grade (fusionDualClass k x) (-a)
  mul {x y z a b} : grade x a → grade y b → (∃ f : z.rep ⟶ x.rep ⊗ y.rep, f ≠ 0) →
    grade z (a+b)

namespace DegreeRelation
variable {k D : Type*} [Field k] [IsAlgClosed k] [Category* D] [FusionCategory k D]
    {G : Type*} [AddGroup G] (d : DegreeRelation k D G)

/-- The unit occurs in every product of a simple with its right dual. -/
theorem unit_in_product (k : Type*) [Field k] [IsAlgClosed k] {D : Type*}
    [Category* D] [FusionCategory k D] (x : SimpleClass D) :
    ∃ f : (fusionUnitClass k).rep ⟶ x.rep ⊗ (fusionDualClass k x).rep, f ≠ 0 := by
  let := simple_rightDual k x.rep
  let t : x.rep ⊗ (fusionDualClass k x).rep ≅ x.rep ⊗ (x.repᘁ : D) :=
    whiskerLeftIso _ (SimpleClass.repOfIso _)
  refine ⟨(fusionUnitClassRepIso k).hom ≫ η_ x.rep (x.repᘁ : D) ≫ t.inv, ?_⟩
  intro h
  apply (exactPairing_maps_ne_zero x.rep (x.repᘁ : D) (id_nonzero _)).1
  simpa using congrArg (fun g => (fusionUnitClassRepIso k).inv ≫ g ≫ t.hom) h

theorem sub {x a b} (ha : d.grade x a) (hb : d.grade x b) :
    d.grade (fusionUnitClass k) (a-b) := by
  rw [sub_eq_add_neg]
  exact d.mul ha (d.dual hb) (unit_in_product k x)

/-- Degrees that become trivial after taking constituents. -/
def kernel : AddSubgroup G where
  carrier := {a | d.grade (fusionUnitClass k) a}
  zero_mem' := d.unit
  neg_mem' := by
    intro a h
    simpa only [Set.mem_ofPred_eq,zero_sub] using d.sub d.unit h
  add_mem' := by
    intro a b h t
    have hb : d.grade (fusionUnitClass k) (-b) := by
      simpa only [zero_sub] using d.sub d.unit t
    simpa only [Set.mem_ofPred_eq,sub_neg_eq_add] using d.sub h hb

/-- Multiplying by a degree of the target unit preserves each fibre. -/
theorem add_right {x a b} (h : d.grade x a) (hb : b ∈ d.kernel) :
    d.grade x (a+b) := by
  let e : x.rep ≅ x.rep ⊗ (fusionUnitClass k).rep :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (fusionUnitClassRepIso k).symm
  exact d.mul h (y := fusionUnitClass k) hb
    ⟨e.hom, fun z => id_nonzero x.rep (by simpa [z] using e.hom_inv_id.symm)⟩

theorem neutral {x a} (h : d.grade x a) (ha : a ∈ d.kernel) : d.grade x 0 := by
  simpa only [add_neg_cancel] using d.add_right h (d.kernel.neg_mem ha)

theorem add_left {x a b} (ha : a ∈ d.kernel) (h : d.grade x b) :
    d.grade x (a+b) := by
  let e : x.rep ≅ (fusionUnitClass k).rep ⊗ x.rep :=
    (λ_ _).symm ≪≫ whiskerRightIso (fusionUnitClassRepIso k).symm _
  exact d.mul (x := fusionUnitClass k) ha h
    ⟨e.hom, fun z => id_nonzero x.rep (by simpa [z] using e.hom_inv_id.symm)⟩

theorem grade_iff_sub_mem {x a} (ha : d.grade x a) (b : G) :
    d.grade x b ↔ b - a ∈ d.kernel := by
  refine ⟨fun hb => d.sub hb ha,fun u => ?_⟩
  simpa only [sub_add_cancel] using d.add_left u ha

theorem grade_iff_neg_add_mem {x a} (ha : d.grade x a) (b : G) :
    d.grade x b ↔ -a + b ∈ d.kernel := by
  constructor
  · intro hb
    have p : -a - -b ∈ d.kernel := d.sub (d.dual ha) (d.dual hb)
    rwa [sub_neg_eq_add] at p
  · intro t
    simpa only [add_neg_cancel_left] using d.add_right ha t

/-- Every supported degree normalizes the kernel. -/
theorem conj_mem {x a b} (h : d.grade x a) (hb : b ∈ d.kernel) :
    a + b + -a ∈ d.kernel := by
  rw [← sub_eq_add_neg]
  exact d.sub (d.add_right h hb) h

theorem kernel_normal (all : ∀ a, ∃ x, d.grade x a) : d.kernel.Normal :=
  ⟨fun _ hb a => d.conj_mem (all a).choose_spec hb⟩

end DegreeRelation
end CatLib
