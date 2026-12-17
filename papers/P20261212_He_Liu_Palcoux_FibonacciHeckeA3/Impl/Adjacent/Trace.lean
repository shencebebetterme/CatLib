/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Overlap
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Rules
public import CatLib.FusionCategory.Center.ActionCharacter

/-! # Transporting module characters

For each simple object of the source the trace of its action on the
module is the dot product of the object's restriction column and the
dual vacuum column. This refines the overlap formula (the unit case).
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter Restriction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid fusionCategory_center

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {D M : Type*} [Category* D] [FusionCategory ℂ D] [Category.{0} M] [Abelian M]
    [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (h : HeckeCenter C) (t : MoritaDualEquivalence (C := C) (D := D) ℂ M)
    (ex : IsExactModuleAction C M)

/-- Over the exceptional column, the overlap with any Morita dual counts
the simple classes of the corresponding module category. -/
theorem exceptional_along (hm : h.m = candidate 2 1) :
    exceptionalRank (h.along t ex).m = Nat.card (SimpleClass M) := by
  let := Fintype.ofEquiv (Fin 29) h.e
  rw [exceptionalRank, ← hm, overlap, ← t.overlap ex, ← h.e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold m
  rw [h.along_e]

/-- The action character in a common center labeling. -/
theorem along_trace [Fintype (SimpleClass M)] (i : SimpleClass C) :
    ∑ j : SimpleClass M, Module.finrank ℂ (j.rep ⟶ i.rep ⊙ₗ j.rep) =
      ∑ x, coeff (h.e x) i * (h.along t ex).m x := by
  let := Fintype.ofEquiv (Fin 29) h.e
  let := SimpleClass.fintype ℂ C
  let : Projective (𝟙_ C) := FusionCategory.projective ℂ _
  let P := centralInductionObj ℂ i.rep
  let G := (t.braidedCenterEquivalence ex).equiv.functor ⋙ Center.forget D
  have e : ∑ j : SimpleClass M, Module.finrank ℂ (j.rep ⟶ i.rep ⊙ₗ j.rep) =
      Module.finrank ℂ (𝟙_ D ⟶ G.obj P) :=
    (ActionProjection.action_character ℂ i.rep (ex.semisimple ℂ)).symm.trans
      (t.vacuumEquiv ex P).finrank_eq.symm
  rw [e, hom_finrank_image ℂ G, ← h.e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [induction_coeff]
  congr 1
  unfold m
  rw [h.along_e, vacuum_eq]
  exact (Linear.homCongr ℂ (Iso.refl _) ((Center.forget D).mapIso
    (SimpleClass.mapRepIso (t.braidedCenterEquivalence ex).equiv.functor (h.e x))).symm).finrank_eq

/-- On the other rank-six candidate the distinguished object would have
trace 26. Its restriction column is unique since it is the underlying
object of central label 9. -/
theorem along_trace_other [Fintype (SimpleClass M)] (hm : h.m = candidate 2 1)
    (alt : (h.along t ex).m = candidate 1 2) (i : SimpleClass C) (p : h.X 9 ≅ i.rep) :
    ∑ j : SimpleClass M, Module.finrank ℂ (j.rep ⟶ i.rep ⊙ₗ j.rep) = 26 := by
  obtain ⟨e, _, cols⟩ := h.exceptional_columns hm
  obtain ⟨q⟩ := Exceptional.largest cols
  have eq : i = e 6 := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨p.symm ≪≫ q⟩
  rw [h.along_trace t ex, eq, alt]
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, Nat.cast_mul, cols]
  decide +kernel

end CatLib.MoritaClassification.HeckeCenter
