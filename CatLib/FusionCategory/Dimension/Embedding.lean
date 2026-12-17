/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:47:25 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Subcategory

/-! # FP dimensions of equivalent fusion subcategories

A fully faithful additive tensor functor identifying the simple objects of
two full fusion subcategories preserves their intrinsic FP dimensions.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
  (S : ClosedSimpleClasses k C) (T : ClosedSimpleClasses k D)

/-- An additive tensor embedding preserves the FP dimension of a subcategory
when its essential image is the specified target subcategory. -/
theorem fpDim_eq_of_embedding (F : C ⥤ D) [F.Additive] [F.Monoidal] (ff : F.FullyFaithful)
    (simple : ∀ i : SimpleClass C, Simple (F.obj i.rep))
    (mem : ∀ X, T.property (F.obj X) ↔ S.property X)
    (surj : ∀ Z, T.property Z → ∃ X, Nonempty (F.obj X ≅ Z)) : T.fpDim = S.fpDim := by
  let := ff.full
  let := ff.faithful
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  obtain ⟨_,_⟩ := exact_of_all_projective F
  let (i : SimpleClass C) : Simple (F.obj i.rep) := simple i
  let f (i : {i // S.mem i}) : {j // T.mem j} := ⟨SimpleClass.of (F.obj i.val.rep),
    (T.simple_rep _).mp (T.property.prop_of_iso (SimpleClass.repOfIso _).symm
      ((mem _).mpr ((S.simple_rep _).mpr i.property)))⟩
  have inj : Function.Injective f := by
    intro i j eq
    have h : SimpleClass.of (F.obj i.val.rep) = SimpleClass.of (F.obj j.val.rep) := congrArg Subtype.val eq
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
    apply Subtype.ext
    simpa using SimpleClass.of_eq_iff.mpr ⟨ff.preimageIso e⟩
  have onto : Function.Surjective f := by
    intro j
    have hj := (T.simple_rep _).mpr j.property
    obtain ⟨X,⟨e⟩⟩ := surj j.val.rep hj
    let : Simple (F.obj X) := Simple.of_iso e
    let : Simple X := F.simple_of_simple_obj X
    have hx := (mem X).mp (T.property.prop_of_iso e.symm hj)
    let i : {i // S.mem i} := ⟨SimpleClass.of X, (S.simple_rep _).mp
      (S.property.prop_of_iso (SimpleClass.repOfIso X).symm hx)⟩
    refine ⟨i,Subtype.ext ?_⟩
    exact (SimpleClass.of_eq_iff.mpr ⟨F.mapIso (SimpleClass.repOfIso X) ≪≫ e⟩).trans j.val.of_rep
  let E := Equiv.ofBijective f ⟨inj,onto⟩
  rw [T.fpDim_eq_sum, S.fpDim_eq_sum,
    Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter T.mem ↔ T.mem i),
    Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i)]
  rw [← E.sum_comp (fun j => fusionFPDim k j.val.rep ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  have e : (E i).val.rep ≅ F.obj i.val.rep := SimpleClass.repOfIso _
  rw [fusionFPDim_iso k e, fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm]

end CatLib.ClosedSimpleClasses
