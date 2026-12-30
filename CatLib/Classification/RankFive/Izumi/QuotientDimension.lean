/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:04:41 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Involution
public import CatLib.Classification.RankFive.Izumi.QuotientArithmetic
public import CatLib.TensorCategory.Equivariantization.Rank
public import CatLib.TensorCategory.ExactSequence.Trivial

/-! # Induction columns of the quotient by the central involution -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "T" => table Model.izumiEquivariantization
variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ] {U : D ⥤ C} (adj : F ⊣ U)
    (ker : ∀ i : SimpleClass C, IsTensorInvertible i.rep → IsSumOfTensorUnits (F.obj i.rep))

include h

theorem sign_heavy : Nonempty ((e 1).rep ⊗ (e 3).rep ≅ (e 4).rep) := by
  let := SimpleClass.fintype ℂ C
  refine iso_of_simple_multiplicities ℂ _ _ ?_
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  change categoryTable ℂ e 1 3 i = _
  rw [h]
  simp only [Equiv.apply_eq_iff_eq]
  exact (by decide : ∀ i, T 1 3 i = if i = 4 then 1 else 0) i

include ker

omit [F.Additive] [F.Linear ℂ] in
theorem sign_forgotten : Nonempty (F.obj (e 1).rep ≅ 𝟙_ D) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  have ix := (invertible_iff h (e 1)).mpr (.inr rfl)
  let := (ix.map F).simple
  exact (ker (e 1) ix).simple (id_nonzero _)

include adj

theorem quotient_dimension (j : SimpleClass D)
    (scale : fusionFPDim ℂ (U.obj j.rep) = 2 * fusionFPDim ℂ j.rep) :
    fusionFPDim ℂ j.rep = 1 ∨ fusionFPDim ℂ j.rep = heavyDim := by
  let := SimpleClass.fintype ℂ C
  let m : Row := fun i => Module.finrank ℂ ((e i).rep ⟶ U.obj j.rep)
  have eq (i l : Fin 5) (f : F.obj (e i).rep ≅ F.obj (e l).rep) : m i = m l := by
    unfold m
    rw [(adjointHomLinearEquiv ℂ adj (e i).rep j.rep).finrank_eq,
      (adjointHomLinearEquiv ℂ adj (e l).rep j.rep).finrank_eq]
    exact (Linear.homCongr ℂ f (Iso.refl j.rep)).finrank_eq
  obtain ⟨s⟩ := sign_forgotten h (F := F) ker
  refine m.quotient_dimensions (fusionFPDim_rep_pos ℂ j)
    ((size_of_object h _).symm.trans scale) ?_ (eq 0 1 ?_) (eq 3 4 ?_)
  · have q := sum_sq_tensor_adjoint_column_le ℂ adj j scale.le
    rw [← e.sum_comp] at q
    exact q
  · rw [unit_label h]
    exact F.mapIso (fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ s.symm
  · exact (λ_ _).symm ≪≫ (s.symm ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso F _ _ ≪≫
      F.mapIso (sign_heavy h).some

theorem quotient_rank (scale : ∀ j : SimpleClass D,
      fusionFPDim ℂ (U.obj j.rep) = 2 * fusionFPDim ℂ j.rep)
    (total : fusionGlobalFPDim (C := D) ℂ = 24 + 12 * Real.sqrt 3) :
    Nat.card (SimpleClass D) = 4 := by
  let := SimpleClass.fintype ℂ D
  rw [fusionGlobalFPDim_eq_sum] at total
  exact quotient_count _ (fun i => quotient_dimension h adj ker i (scale i)) total

end CatLib.RankFive.Izumi
