/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:56:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorConstituents
public import CatLib.FusionCategory.Dimension.Epimorphism
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Cyclic degrees under passage to constituents

A simple constituent can come from several different degrees. The
possible degrees of the unit form a subgroup, and all degrees of any
one simple agree modulo that subgroup. Passing to the actual support
of the resulting grading makes it faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Possible degrees for the simple objects of a fusion subcategory. -/
structure CyclicDegrees (k : Type*) [Field k] [IsAlgClosed k] (D : Type*)
    [Category* D] [FusionCategory k D] (n : ℕ) where
  grade : SimpleClass D → ZMod n → Prop
  unit : grade (fusionUnitClass k) 0
  dual {x a} : grade x a → grade (fusionDualClass k x) (-a)
  mul {x y z a b} : grade x a → grade y b → (∃ f : z.rep ⟶ x.rep ⊗ y.rep, f ≠ 0) →
    grade z (a+b)

namespace CyclicDegrees
variable {k D : Type*} [Field k] [IsAlgClosed k] [Category* D] [FusionCategory k D]
    {n : ℕ} (d : CyclicDegrees k D n)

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
def kernel : AddSubgroup (ZMod n) where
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

theorem neutral {x a} (h : d.grade x a) (ha : a ∈ d.kernel) : d.grade x 0 := by
  have t : d.grade (fusionUnitClass k) (-a) := d.kernel.neg_mem ha
  let e : x.rep ≅ x.rep ⊗ (fusionUnitClass k).rep :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (fusionUnitClassRepIso k).symm
  simpa only [add_neg_cancel] using d.mul h t (z := x)
    ⟨e.hom, fun h => id_nonzero x.rep (by simpa [h] using e.hom_inv_id.symm)⟩

/-- All the degrees that occur, as a subgroup of the cyclic quotient. -/
def support : AddSubgroup (ZMod n ⧸ d.kernel) where
  carrier := {c | ∃ x a, d.grade x a ∧ QuotientAddGroup.mk' d.kernel a = c}
  zero_mem' := ⟨_,_,d.unit,map_zero _⟩
  neg_mem' := by
    rintro _ ⟨x,a,h,rfl⟩
    exact ⟨_,_,d.dual h,map_neg _ _⟩
  add_mem' := by
    rintro _ _ ⟨x,a,h,rfl⟩ ⟨y,b,t,rfl⟩
    have nz : ¬ IsZero (x.rep ⊗ y.rep) := by
      intro z
      have zero := fusionFPDim_of_isZero k z
      rw [fusionFPDim_tensor] at zero
      exact (mul_pos (fusionFPDim_rep_pos k x) (fusionFPDim_rep_pos k y)).ne' zero
    obtain ⟨S,s,f,m⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nz
    let i := SimpleClass.of S
    let g := (SimpleClass.repOfIso S).hom ≫ f
    refine ⟨i,a+b,d.mul h t ⟨g, ?_⟩, map_add _ _ _⟩
    intro hg
    exact id_nonzero i.rep ((cancel_mono g).mp (by simp [hg]))

/-- Two proposed degrees of the same simple yield the same support label. -/
theorem unique {x a b} (h : d.grade x a) (t : d.grade x b) :
    QuotientAddGroup.mk' d.kernel a = QuotientAddGroup.mk' d.kernel b :=
  QuotientAddGroup.eq_iff_sub_mem.mpr (d.sub h t)

/-- A multivalued cyclic grading determines a faithful cyclic extension
of its zero component, with no surjectivity requirement on the original labels. -/
theorem extension (pos : 0 < n) {P Q : ObjectProperty D} (le : P ≤ Q)
    (zero : ∀ x : SimpleClass D, P x.rep ↔ d.grade x 0)
    (all : ∀ x : SimpleClass D, Q x.rep ↔ ∃ a, d.grade x a) :
    IsCyclicFusionExtension P Q := by
  let : NeZero n := ⟨pos.ne'⟩
  let : IsAddCyclic (ZMod n ⧸ d.kernel) := isAddCyclic_of_surjective
    (QuotientAddGroup.mk' d.kernel) (QuotientAddGroup.mk'_surjective _)
  let e := (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic d.support)).symm
  let I := {x : SimpleClass D // Q x.rep}
  choose a ha using fun x : I => (all x.val).mp x.property
  let l (x : I) : d.support := ⟨QuotientAddGroup.mk' d.kernel (a x), _, _, ha x, rfl⟩
  refine ⟨le, Nat.card d.support, Nat.card_pos, fun x => e (l x), ?_, ?_, ?_⟩
  · intro j
    obtain ⟨u, rfl⟩ := e.surjective j
    obtain ⟨x,b,h,t⟩ := u.property
    let i : I := ⟨x,(all x).mpr ⟨b,h⟩⟩
    exact ⟨i,congrArg e (Subtype.ext ((d.unique (ha i) h).trans t))⟩
  · intro i
    rw [zero, map_eq_zero_iff _ e.injective]
    constructor
    · intro h
      exact Subtype.ext ((d.unique (ha i) h).trans (map_zero _))
    · intro h
      exact d.neutral (ha i) ((QuotientAddGroup.eq_zero_iff _).mp
        (show QuotientAddGroup.mk' d.kernel (a i) = 0 from congrArg Subtype.val h))
  · intro i j m h
    rw [← map_add]
    exact congrArg e (Subtype.ext ((d.unique (ha m) (d.mul (ha i) (ha j) h)).trans
      (map_add _ _ _)))

end CyclicDegrees
end CatLib
