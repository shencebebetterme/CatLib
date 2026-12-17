/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:23:53 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Support
public import CatLib.TensorCategory.Equivariantization.Dimension

/-! # Equivariantization of invariant fusion subcategories

Frobenius reciprocity for two specified supports restricts the regular-object
calculation to an invariant subcategory `S`. Its equivariant inverse image has
dimension `|G| * FPdim(S)`, regardless of the action on the complement.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.Monoidal
open scoped Classical
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)]

namespace ClosedSimpleClasses

variable (S : ClosedSimpleClasses k C)

/-- Only the simples in `S` contribute to the FP dimension of an object of `S`. -/
theorem fpDim_sum_of_mem {X : C} (hx : S.property X) :
    fusionFPDim k X = ∑ i ∈ Finset.univ.filter S.mem,
      (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep := by
  rw [fusionFPDim_sum_simples]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi miss
  have hz : Module.finrank k (i.rep ⟶ X) = 0 := by
    by_contra hn
    exact miss (Finset.mem_filter.mpr ⟨hi, hx i
      (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hn))⟩)
  rw [hz, Nat.cast_zero, zero_mul]

/-- Restricted Frobenius reciprocity for `F ⊣ U`, with `F(S) ⊆ T` and `U(T) ⊆ S`. -/
theorem fpDim_adjoint_pairing [Fintype (SimpleClass D)] (T : ClosedSimpleClasses k D)
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] (adj : F ⊣ U)
    (hf : ∀ i, S.mem i → T.property (F.obj i.rep))
    (hu : ∀ j, T.mem j → S.property (U.obj j.rep)) :
    ∑ i ∈ Finset.univ.filter S.mem, fusionFPDim k (F.obj i.rep) * fusionFPDim k i.rep =
      ∑ j ∈ Finset.univ.filter T.mem, fusionFPDim k j.rep * fusionFPDim k (U.obj j.rep) := by
  calc
    _ = ∑ i ∈ Finset.univ.filter S.mem, ∑ j ∈ Finset.univ.filter T.mem,
        fusionFPDim k j.rep * ((Module.finrank k (i.rep ⟶ U.obj j.rep) : ℝ) * fusionFPDim k i.rep) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [T.fpDim_sum_of_mem (hf i (Finset.mem_filter.mp hi).2), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [simple_hom_finrank_swap k j.rep, (FusionCenter.adjointHomLinearEquiv k adj i.rep j.rep).finrank_eq]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, S.fpDim_sum_of_mem (hu j (Finset.mem_filter.mp hj).2)]

open EquivariantObject CategoricalGroupAction
variable {G : Type*} [Group G] [CategoricalGroupAction G C] [TensorGroupAction k G C]

omit [Fintype (SimpleClass C)] [TensorGroupAction k G C] in
/-- If every translate `T g X` belongs to `S`, so does the carrier of `Ind X`. -/
theorem induction_mem [Finite G] {X : C} (h : ∀ g : G, S.property ((act C g).obj X)) :
    S.property ((induction G C).obj X).obj := by
  rintro i ⟨f,hf⟩
  by_contra miss
  apply hf
  change _ = (0 : i.rep ⟶ ⨁ orbit G X)
  apply biproduct.hom_ext
  intro g
  rw [zero_comp]
  by_contra hn
  exact miss (h g i ⟨_,hn⟩)

variable [Fintype G] [NeZero (Fintype.card G : k)] [Fintype (SimpleClass (EquivariantObject G C))]

/-- Under equivariantization, an invariant fusion subcategory has dimension
`FPdim(Sᴳ) = |G| * FPdim(S)`. Stability need only be tested on simple labels. -/
theorem fpDim_equivariant (stable : ∀ i, S.mem i → ∀ g : G, S.property ((act C g).obj i.rep)) :
    (S.comapTensor (forget G C)).fpDim = Fintype.card G * S.fpDim := by
  let T := S.comapTensor (forget G C)
  have pair := T.fpDim_adjoint_pairing S (coinductionAdjunction G C) (fun _ h => h)
    (fun i hi => (S.comapTensor_property (forget G C) _).mpr (S.induction_mem (stable i hi)))
  rw [fpDim_eq_sum, fpDim_eq_sum, Finset.mul_sum]
  refine Eq.trans ?_ (pair.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    exact (sq _).trans (by rw [← fpDim_forget k i.rep]; rfl)
  · apply Finset.sum_congr rfl
    intro j _
    rw [fpDim_induction]
    ring

end ClosedSimpleClasses
end CatLib
