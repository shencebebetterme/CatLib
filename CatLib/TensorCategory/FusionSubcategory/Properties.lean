/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.FusionSubcategory.
-/
module
public import CatLib.CategoryTheory.Semisimple.SchurFamily.Properties
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion.Properties
public import CatLib.TensorCategory.FullSubcategory.Properties
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.ThickMonoidal.Properties
public import CatLib.TensorCategory.Quotient

@[expose] public section
open CatLib
/-! # Fusion subcategories of a fusion category are rigid -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace CatLib.TensorCategory

namespace IsThickMonoidal

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C] (K : ObjectProperty C)
  [IsThickMonoidal K]

include k in
/-- A fusion subcategory of a fusion category over an algebraically closed field contains
every left dual of each of its objects. -/
theorem prop_leftDual {X Y : C} [ExactPairing Y X] (hX : K X) : K Y :=
  prop_leftDual_of_split k K (AdmitsLocallyFinite.exists_eq_smul_id_of_simple k) hX

end AlgClosed

end IsThickMonoidal

section Surjective

universe v' u'

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsLocallyFinite k C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [AdmitsLocallyFinite k D] [HasSimpleBiproducts D]

include k

omit [Linear k C] [AdmitsLocallyFinite k C] in
/-- For an additive monoidal functor to a locally finite semisimple category, the values of the
functor generate the whole target as a fusion subcategory exactly when the functor is
surjective, that is, when every simple object is a subquotient of a value: in the target,
subquotients are direct summands and every object is a direct sum of simple objects. -/
theorem thickClosure_obj_eq_top_iff_simpleSubquotients (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    thickClosure (fun Y : D => ∃ X : C, Y = F.obj X) = ⊤ ↔ DominantBySimpleSubquotients F := by
  rw [thickClosure_obj_eq]
  constructor
  · intro h S _
    have hS : (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) S := by rw [h]; trivial
    obtain ⟨X, ⟨r⟩⟩ := hS
    have : IsSplitMono r.i := ⟨⟨⟨r.r, r.retract⟩⟩⟩
    exact ⟨X, S, r.i, 𝟙 S, inferInstance, inferInstance⟩
  · intro h
    have hK := isThickMonoidal_retract_obj F
    ext Z
    simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
    have := fun X Y : D => AdmitsLocallyFinite.finite_hom (k := k) X Y
    refine IsThickMonoidal.prop_of_forall_out k
      (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) fun a _ => ?_
    obtain ⟨X, B, i, q, hi, hq⟩ := h a.rep inferInstance
    obtain ⟨r, hr⟩ := SemisimpleAbelian.exists_retraction_of_mono
      (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f) i
    obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_section_of_epi
      (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f) q
    exact ⟨X, ⟨⟨s ≫ i, r ≫ q, by rw [Category.assoc, reassoc_of% hr, hs]⟩⟩⟩

/-- In a semisimple target the same criterion is equivalent to dominance
on every object of the target. -/
theorem thickClosure_obj_eq_top_iff_isDominant (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    thickClosure (fun Y : D => ∃ X : C, Y = F.obj X) = ⊤ ↔ IsDominant F := by
  let := AdmitsLocallyFinite.toAbelian k C
  let := AdmitsLocallyFinite.toAbelian k D
  exact (thickClosure_obj_eq_top_iff_simpleSubquotients k F).trans
    (isDominant_iff_simpleSubquotients F
      (fun Y => (hasSimpleBiproduct_iff Y).mp (HasSimpleBiproducts.decompose Y))).symm

end Surjective

end CatLib.TensorCategory
