/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.RankBound
public import CatLib.TensorCategory.GradingFPdim
public import CatLib.Models.GradedVec.Scalar.CenterLift

@[expose] public section
open CatLib
/-! # Fully faithful functors onto fusion categories of small Frobenius–Perron dimension -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [AdmitsFusion k D]

omit [IsAlgClosed k] in
include k in
/-- A fully faithful linear functor between fusion categories over an algebraically closed
field is essentially surjective when its essential image contains a representative of every
class of simple objects of the target. -/
theorem essSurj_of_forall_essImage_out (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (hall : ∀ a : SimpleClass D, F.essImage a.rep) : F.EssSurj := by
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := AdmitsLocallyFinite.hasKernels k D
  have hic : IsIdempotentComplete C := by
    obtain ⟨a, -⟩ := (inferInstance : AdmitsFusion k C).abelian
    infer_instance
  refine Functor.essSurj_of_sum_comp_eq_id F fun Y => ?_
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
  have hW : ∀ j : Fin n, ∃ W : C, Nonempty (F.obj W ≅ S j) := by
    intro j
    have := hS j
    obtain ⟨W, ⟨e⟩⟩ := hall (SimpleClass.of (S j))
    exact ⟨W, ⟨e ≪≫ (SimpleClass.rep_iso (S j)).some⟩⟩
  choose W hW using hW
  refine ⟨Fin n, inferInstance, W, fun j => i.hom ≫ b.π j ≫ (hW j).some.inv,
    fun j => (hW j).some.hom ≫ b.ι j ≫ i.inv, ?_⟩
  have h4 : ∀ j : Fin n, (i.hom ≫ b.π j ≫ (hW j).some.inv) ≫ (hW j).some.hom ≫ b.ι j ≫ i.inv =
      i.hom ≫ (b.π j ≫ b.ι j) ≫ i.inv := by
    intro j
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [h4]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
    Iso.hom_inv_id]

/-- The Frobenius–Perron dimension of the source of a fully faithful linear monoidal functor
between fusion categories is the sum of `FPdim(a) ^ 2` over the classes `a` of simple objects of
the target in its essential image. -/
theorem FPdimCat_eq_sum_essImage (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] [Fintype (SimpleClass D)]
    [DecidablePred fun a : SimpleClass D => F.essImage a.rep] :
    fusionGlobalFPDim (C := C) k =
      ∑ a : SimpleClass D with F.essImage a.rep, FPdim a.rep ^ 2 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ := AdmitsLocallyFinite.toAbelian k D
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k F
  rw [fusionGlobalFPDim_eq_sum]
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  refine Finset.sum_bij (fun c _ => SimpleClass.mapOfFull k F c) (fun c _ => ?_)
    (fun c _ c' _ h => SimpleClass.mapOfFull_injective k F h) (fun a ha => ?_) fun c _ => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (SimpleClass.essImage_out_iff k F _).2 ⟨c, rfl⟩⟩
  · obtain ⟨c, hc⟩ := (SimpleClass.essImage_out_iff k F a).1 (Finset.mem_filter.1 ha).2
    exact ⟨c, Finset.mem_univ _, hc⟩
  · let j := SimpleClass.repMapOfFullIso k F c
    rw [FrobeniusPerron.FPdim_eq_of_iso j, FrobeniusPerron.FPdim_map_obj k k F c.rep]

include k in
/-- A fully faithful linear monoidal functor between fusion categories over an algebraically
closed field is essentially surjective when the Frobenius–Perron dimension of the target is at
most that of the source. -/
theorem essSurj_of_FPdimCat_le (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (h : fusionGlobalFPDim (C := D) k ≤ fusionGlobalFPDim (C := C) k) : F.EssSurj := by
  classical
  have hfin : Finite (SimpleClass D) := SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  refine essSurj_of_forall_essImage_out k F fun a => ?_
  by_contra ha
  rw [FPdimCat_eq_sum_essImage k F, fusionGlobalFPDim_eq_sum] at h
  have hlt : (∑ b : SimpleClass D with F.essImage b.rep, FPdim b.rep ^ 2) <
      ∑ b : SimpleClass D, FPdim b.rep ^ 2 :=
    Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ a)
      (fun hm => ha (Finset.mem_filter.1 hm).2)
      (pow_pos (lt_of_lt_of_le one_pos
        (FrobeniusPerron.one_le_FPdim k a.rep (Simple.not_isZero _))) 2)
      fun b _ _ => sq_nonneg _
  exact absurd h (not_le.2 hlt)

end CatLib.TensorCategory
