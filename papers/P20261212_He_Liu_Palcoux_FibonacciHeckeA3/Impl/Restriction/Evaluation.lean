/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.EvaluationGram
public import CatLib.FusionCategory.Frobenius.LocalInternalEnd
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Lift
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Mixed
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Overlap

/-! # Evaluation of simple endofunctors at a minimum

Evaluating each simple module endofunctor at the chosen root gives a matrix
of nonnegative integers. Its row Gram is calculated from the action alone.
Weighting its rows by the powers of φ gives the list of FP dimensions of
the dual simples, in the same order as the columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits Matrix
open DualModuleCategory Actions ModuleInternalHom SemisimpleModuleModel
open scoped goldenRatio MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 470000

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {M : SemisimpleModuleModel.{u} ℂ C} {r : Model} (H : HeckeRules C)

theorem weight_ratio [Fintype (SimpleClass M.carrier)]
    (f : Fin r.rank ≃ SimpleClass M.carrier)
    (hf : ∀ c i j, moduleActionMatrix ℂ (H.e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ)) (i : Fin r.rank) :
    mixedWeight M (f i).rep = φ ^ r.triple.height i * mixedWeight M (f r.root).rep := by
  have rise (c : Color) (j : Fin r.rank)
      (hh : r.triple.height (r.triple.mate c j) = r.triple.height j + 1) :
      mixedWeight M (f (r.triple.mate c j)).rep = φ * mixedWeight M (f j).rep := by
    have a := IsModuleFPDimension.actionMatrix ℂ M.semisimple (mixedWeight_spec M).1
      (H.e (generator c)).rep (f j)
    have len (c) : (word (generator c)).length = 1 := by revert c; decide
    have sym (k) : r.triple.N c k j = r.triple.N c j k :=
      congrArg (fun A => A j k) (r.symmetric c)
    rw [← f.sum_comp, hecke_dimensions ℂ H.e H.unit H.fusion, len] at a
    simp only [hf, sym] at a
    simpa [Triple.N, hh, ite_mul] using a
  have path := r.connected r.root i
  induction path with
  | refl =>
    rw [show r.triple.height r.root = 0 by cases r <;> decide, pow_zero, one_mul]
  | @tail j k p e ih =>
    obtain ⟨c,rfl⟩ := e
    obtain ⟨inv,up|down⟩ := r.matching c j
    · rw [rise c j up, ih, up, pow_succ]; ring
    · have t := rise c (r.triple.mate c j) (by rw [inv, down])
      rw [inv, ih, down, pow_succ] at t
      apply mul_left_cancel₀ Real.goldenRatio_pos.ne'
      rw [← t]; ring

private theorem comparison_dimension (M : SemisimpleModuleModel.{u} ℂ C)
    (j : SimpleClass M.partner.carrier) :
    letI := finite_model M
    letI := M.nonzero
    letI := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
    letI := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
    fusionFPDim ℂ (SimpleClass.mapEquivalence
      ((mopEquiv M.partner.carrier).trans M.comparison.equiv).functor j).rep =
      fusionFPDim ℂ j.rep := by
  let := finite_model M
  let := M.nonzero
  let := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
  let := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
  let := FusionCategory.reverseTensor (C := M.partner.carrier) (k := ℂ)
  let F := M.comparison.equiv.functor
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  refine (fusionFPDim_iso ℂ (SimpleClass.mapRepIso ((mopEquiv M.partner.carrier).trans M.comparison.equiv).functor j)).trans ?_
  exact (fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm (mop j.rep)).trans (fusionFPDim_reverse ℂ _)

theorem evaluation [Fintype (SimpleClass M.partner.carrier)] (hr : H.Lifts M r) :
    ∃ F : Matrix (Fin r.rank) (SimpleClass M.partner.carrier) ℤ,
      (∀ i j, 0 ≤ F i j) ∧ F * Fᵀ = r.leftGram ∧
      ∀ j, fusionFPDim ℂ j.rep = ∑ i, (F i j : ℝ) * φ ^ r.triple.height i := by
  let := finite_model M
  let := M.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  let := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
  let := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
  let := SimpleClass.fintype ℂ (DualModuleCategory C M.carrier ℂ)
  let g := SimpleClass.equivOfEquivalence
    ((mopEquiv M.partner.carrier).trans M.comparison.equiv)
  obtain ⟨f,hf⟩ := hr
  let m := f r.root
  let h := fusionWitness (C := C) ℂ m.rep m.rep
  let A := fusionObject (C := C) ℂ m.rep m.rep
  let V (j) := (g j).rep.unmop.obj.toFunctor.obj m.rep
  let F : Matrix (Fin r.rank) (SimpleClass M.partner.carrier) ℤ :=
    fun i j => Module.finrank ℂ ((f i).rep ⟶ V j)
  refine ⟨F, fun _ _ => Int.natCast_nonneg _, ?_, ?_⟩
  · have obj : GoldenRatio.HasMultiplicities H.e r.profile A := by
      let u : (H.e 0).rep ≅ 𝟙_ C :=
        eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
      have diag := (r.diagonal_iff_action ℂ H.e u H.sd H.fusion M.semisimple
        M.indecomposable m).mpr ⟨f, rfl, hf⟩
      intro i
      let : (actionRight C m.rep).Additive := Functor.additive_of_preserves_binary_products _
      rw [(actingHomLinearEquiv ℂ h (H.e i).rep).finrank_eq,
        ← (M.semisimple _).finrank_simple_swap ℂ m]
      exact diag i
    ext i j
    rw [← r.leftGram_of_action H.e H.unit H.fusion M.semisimple f hf A obj, Matrix.mul_apply]
    have t := evaluation_gram M.semisimple M.indecomposable m.rep h (f i) (f j)
    rw [← g.sum_comp] at t
    simp only [F, Matrix.transpose_apply, moduleActionMatrix, V]
    exact_mod_cast t
  · intro j
    obtain ⟨d,n⟩ := mixedWeight_spec M
    have a := dimension_evaluation d M.semisimple M.indecomposable n (g j).rep m.rep
    apply mul_right_cancel₀ (d.simple_pos m).ne'
    rw [← comparison_dimension M j]
    refine a.symm.trans ?_
    rw [← Frobenius.Local.dim_sum d M.semisimple (V j), ← f.sum_comp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (M.semisimple _).finrank_simple_swap ℂ (f i), H.weight_ratio (M := M) (r := r) f hf i]
    simp [F, m, mul_assoc]

end CatLib.MoritaClassification.HeckeRules
