/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Weakly integral fusion categories that are not integral are graded by a group with two
elements.
-/
public import CatLib.TensorCategory.Grading.Laws
public import CatLib.TensorCategory.RankBound
public import CatLib.TensorCategory.SimpleClassSubcategory

@[expose] public section
open CatLib
/-! # The grading of a weakly integral fusion category that is not integral -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

/-- The grading of a fusion category by a function on the classes of simple objects that is
multiplicative on the fusion rule: the objects of degree `g` are those all of whose simple
constituents have degree `g`. -/
noncomputable def Grading.ofSimpleClassDegree {G : Type w'} [Group G] (deg : SimpleClass C → G)
    (hdeg : ∀ x y z : SimpleClass C, fusionMultiplicity k x.rep y.rep z.rep ≠ 0 →
      deg z = deg x * deg y) : Grading G C :=
  haveI := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  Grading.ofTensorAdditive (fun g => ofSimpleClasses {a | deg a = g})
    (by
      rintro g h Z W hZ hW a ⟨f, hf⟩
      have hfin := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
      obtain ⟨DZ⟩ := nonempty_decomposition_out k Z
      obtain ⟨DW⟩ := nonempty_decomposition_out k W
      have hid : 𝟙 (Z ⊗ W) = ∑ i, ∑ j, (DZ.π i ⊗ₘ DW.π j) ≫ (DZ.ι i ⊗ₘ DW.ι j) := by
        rw [← id_tensorHom_id, ← DZ.total, sum_tensor]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← DW.total, tensor_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tensorHom_comp_tensorHom]
      have hex : ∃ i j, f ≫ (DZ.π i ⊗ₘ DW.π j) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hf
        rw [← Category.comp_id f, hid, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Category.assoc, hcon i j, zero_comp]
      obtain ⟨i, j, hij⟩ := hex
      have hi : deg (DZ.idx i) = g := hZ _ ⟨DZ.ι i, fun h0 => by
        apply SimpleClass.id_out_ne_zero (DZ.idx i)
        rw [← DZ.ι_π i, h0, zero_comp]⟩
      have hj : deg (DW.idx j) = h := hW _ ⟨DW.ι j, fun h0 => by
        apply SimpleClass.id_out_ne_zero (DW.idx j)
        rw [← DW.ι_π j, h0, zero_comp]⟩
      change deg a = g * h
      rw [← hi, ← hj]
      exact hdeg _ _ a (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hij⟩).ne')
    (by
      intro g h hgh X Y hX hY f
      obtain ⟨DX⟩ := nonempty_decomposition_out k X
      have h0 : ∀ i, DX.ι i ≫ f = 0 := fun i => by
        by_contra hne
        have hi : deg (DX.idx i) = g := hX _ ⟨DX.ι i, fun h0 => by
          apply SimpleClass.id_out_ne_zero (DX.idx i)
          rw [← DX.ι_π i, h0, zero_comp]⟩
        exact hgh (hi.symm.trans (hY _ ⟨DX.ι i ≫ f, hne⟩))
      rw [← Category.id_comp f, ← DX.total, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, h0 i, comp_zero])
    (by
      intro X
      have := AdmitsLocallyFinite.hasKernels k C
      obtain ⟨n, S, b, hS, hb, hX⟩ := CatLib.HasSimpleBiproducts.decompose X
      have hex : ∀ i, ∃ a : SimpleClass C, Nonempty (S i ≅ a.rep) := fun i =>
        SimpleClass.exists_iso_rep (S i) (hS i)
      choose a ha using hex
      refine ⟨n, fun i => deg (a i), S, b, fun i c hc => ?_, hb, hX⟩
      obtain ⟨f, hf⟩ := hc
      obtain ⟨e⟩ := ha i
      have hca : c = a i := by
        by_contra hne
        have h1 := SimpleClass.homOrthogonal_out.eq_zero hne (f ≫ e.hom)
        exact hf (by rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h1, zero_comp])
      change deg c = deg (a i)
      rw [hca])
    (by
      intro g n Y b hb hY a ha
      obtain ⟨f, hf⟩ := ha
      have hex : ∃ i, f ≫ b.π i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hf
        rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hcon i, zero_comp]
      obtain ⟨i, hi⟩ := hex
      exact hY i a ⟨f ≫ b.π i, hi⟩)

end CatLib.TensorCategory
