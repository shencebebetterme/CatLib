/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:17:23 +08:00
-/
module

public import CatLib.FusionCategory.MugerLattice
public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Tensor products across fusion subcategories with trivial intersection

If two fusion subcategories intersect only in sums of units, tensoring one
simple from each gives a simple object, and its two factors are unique.
The Hom calculation applies to arbitrary supported objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib.ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
section Braided
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- Nondegeneracy of a subcategory makes its intersection with the ambient
centralizer trivial on simple classes. -/
theorem eq_unit_of_mem_centralizer (nd : IsMugerNondegenerate S.Category)
    (i : SimpleClass C) (hs : S.mem i) (ht : S.centralizer.mem i) : i = fusionUnitClass k := by
  let := S.fusionCategory
  let := BraidedFusionCategory.ofExisting k S.Category
  let I : S.Category := ⟨i.rep, (S.simple_rep i).mpr hs⟩
  let : S.property.ι.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let : Simple (S.property.ι.obj I) := inferInstanceAs (Simple i.rep)
  let : Simple I := S.property.ι.simple_of_simple_obj I
  let b := SimpleClass.of I
  have eq := (isMugerNondegenerate_iff k).mp nd b (fun j => by
    apply S.property.ι.map_injective
    have h : Centralizes i.rep j.rep.obj := ht j.rep.obj j.rep.property
    let e := S.property.ι.mapIso (SimpleClass.repOfIso I)
    exact (h.symm.of_mono_right e.hom).symm)
  have eq' := congrArg (fun a : SimpleClass S.Category => (S.simpleEquiv a).val) eq
  rw [S.unit_label] at eq'
  let := S.simple_underlying b.rep
  rw [S.simpleEquiv_val] at eq'
  refine (SimpleClass.of_rep i).symm.trans ((SimpleClass.of_eq_iff.mpr ?_).trans eq')
  exact ⟨(S.property.ι.mapIso (SimpleClass.repOfIso I)).symm⟩

end Braided

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}
variable (disjointSimples : ∀ i : SimpleClass C, S.mem i → T.mem i → i = fusionUnitClass k)
include disjointSimples

/-- Between objects in the two subcategories, only the unit summands contribute. -/
theorem hom_finrank_of_unit_intersection {A B : C} (ha : S.property A) (hb : T.property B) :
    Module.finrank k (A ⟶ B) = Module.finrank k ((fusionUnitClass k).rep ⟶ A) *
      Module.finrank k ((fusionUnitClass k).rep ⟶ B) := by
  let u := fusionUnitClass (C := C) k
  have h := hom_finrank_map_eq_sum_simples k (𝟭 C) A B
  change Module.finrank k (A ⟶ B) = ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ B) * Module.finrank k (A ⟶ i.rep) at h
  rw [h, Finset.sum_eq_single u, ← simple_hom_finrank_swap k u.rep A, Nat.mul_comm]
  · intro i _ ne
    rw [← simple_hom_finrank_swap k i.rep A]
    by_contra nz
    have z := mul_ne_zero_iff.mp nz
    exact ne (disjointSimples i (ha i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z.2)))
      (hb i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z.1))))
  · simp

/-- The dimension of a Hom space between products factors through the two subcategories. -/
theorem tensorProduct_hom_finrank {a b c d : C} (ha : S.property a) (hb : T.property b)
    (hc : S.property c) (hd : T.property d) :
    Module.finrank k (a ⊗ b ⟶ c ⊗ d) = Module.finrank k (c ⟶ a) * Module.finrank k (b ⟶ d) := by
  let move := (tensorRightHomLinearEquiv k a b (bᘁ : C) (c ⊗ d)).trans
    ((Linear.homCongr k (Iso.refl _) (α_ c d (bᘁ : C))).trans
      (tensorLeftHomLinearEquiv k a c (cᘁ : C) (d ⊗ (bᘁ : C))).symm)
  have coeff (a b : C) : Module.finrank k ((fusionUnitClass k).rep ⟶ b ⊗ aᘁ) =
      Module.finrank k (a ⟶ b) := by
    rw [(Linear.homCongr k (fusionUnitClassRepIso (C := C) k) (Iso.refl (b ⊗ aᘁ))).finrank_eq,
      ← (tensorRightHomLinearEquiv k (𝟙_ C) a (aᘁ : C) b).finrank_eq,
      (Linear.homCongr k (λ_ a) (Iso.refl b)).finrank_eq]
  rw [move.finrank_eq, hom_finrank_of_unit_intersection disjointSimples
    (ObjectProperty.prop_tensor (S.rightDual_mem hc) ha) (ObjectProperty.prop_tensor hd (T.rightDual_mem hb)),
    coeff, simple_hom_finrank_swap k (fusionUnitClass k).rep _,
    (Linear.homCongr k (Iso.refl _) (fusionUnitClassRepIso (C := C) k)).finrank_eq,
    (tensorLeftHomLinearEquiv k a c (cᘁ : C) (𝟙_ C)).finrank_eq,
    (Linear.homCongr k (Iso.refl a) (ρ_ c)).finrank_eq, FusionCenter.hom_finrank_symmetric k a c]

/-- The tensor product of simple objects from the two subcategories is simple. -/
theorem simple_tensorProduct {a b : C} [Simple a] [Simple b] (ha : S.property a) (hb : T.property b) :
    Simple (a ⊗ b) := by
  apply (IsMultifusionCategory.semisimple (k := k) _).simple_of_end_finrank_one k
  rw [tensorProduct_hom_finrank disjointSimples ha hb ha hb, finrank_endomorphism_simple_eq_one k a,
    finrank_endomorphism_simple_eq_one k b, one_mul]

end CatLib.ClosedSimpleClasses
