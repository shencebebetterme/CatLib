/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Involution
public import CatLib.CategoryTheory.Semisimple.LinearTransformations

/-! # The mixed term of the joint trace at rank two

A twisted equivalence with a fixed simple fixes both classes. Evaluation
by a dual simple scales the two dimension weights by its FP dimension.
The irrationality of the golden ratio recovers both integral columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Actions DualModuleCategory
open scoped Classical MonoidalLeftAction goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (M : SemisimpleModuleModel.{u} ℂ C)
    (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (U : ModuleEquivalence C M.carrier (M.restrict F).carrier)
local notation "D" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
attribute [local instance] mixedAbelian mixedFinite

variable (e : Fin 7 ≃ SimpleClass (RightExactModuleFunctor C M.carrier M.carrier ℂ))
  (H : HeckeRules C) (swap : H.Reverses F) (lift : H.Lifts M .r2)
  (dims : letI := finite_model M
          letI := M.nonzero
          letI := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
          letI := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
          ∀ j, fusionFPDim ℂ (mop (e j).rep) = Row.r2.dim j)

include swap lift in
private theorem all_fixed (t : SimpleClass M.carrier) :
    Nonempty ((show M.carrier from U.toFunctor.obj t.rep) ≅ t.rep) := by
  obtain ⟨w,⟨hw⟩⟩ := Diagram.Involution.fixed H swap lift U
  let E : Equiv.Perm (SimpleClass M.carrier) := SimpleClass.equivOfEquivalence U.toFunctor.asEquivalence
  let a (i : SimpleClass M.carrier) : (E i).rep ≅ (show M.carrier from U.toFunctor.obj i.rep) :=
    SimpleClass.mapRepIso U.toFunctor i
  have hw' : E w = w := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨a w ≪≫ hw⟩
  obtain ⟨f,-⟩ := lift
  change Fin 2 ≃ SimpleClass M.carrier at f
  have p : E t = t := by
    by_cases tw : t = w
    · exact tw ▸ hw'
    have r := f.symm.injective.ne tw
    have s := f.symm.injective.ne (E.injective.ne tw)
    rw [hw'] at s
    apply f.symm.injective
    omega
  exact ⟨(a t).symm ≪≫ eqToIso (congrArg SimpleClass.rep p)⟩

include swap lift in
private theorem twisted_mult (X : M.carrier) (t : SimpleClass M.carrier) :
    Module.finrank ℂ (t.rep ⟶ (show M.carrier from U.toFunctor.obj X)) =
      Module.finrank ℂ (t.rep ⟶ X) := by
  let T : M.carrier ⥤ M.carrier := U.toFunctor
  let : T.Linear ℂ := ModuleFunctor.linearOfAction ℂ U.toModuleFunctor
  let : T.IsEquivalence := U.isEquivalence
  let : T.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨q⟩ := all_fixed M F U H swap lift t
  let L := LinearEquiv.ofBijective (T.mapLinearMap ℂ (X := t.rep) (Y := X))
    ⟨T.map_injective,T.map_surjective⟩
  exact (Linear.homCongr ℂ q.symm (Iso.refl (T.obj X))).finrank_eq.trans L.finrank_eq.symm

private def entry (j : Fin 7) (m n : Fin 2) : ℕ :=
  (if m = n then Row.r2.a j else 0) + Row.r2.b j * rank2.N s₁ m n

private theorem entry_eval (j : Fin 7) (n : Fin 2) (x y : ℝ) (h : y = φ * x) :
    entry j 0 n * x + entry j 1 n * y = Row.r2.dim j * (if n = 0 then x else y) := by
  fin_cases n
  · simp [entry, Row.dim, h, rank2, Triple.N]
    ring
  · simp [entry, Row.dim, h, rank2, Triple.N]
    linear_combination -(Row.r2.b j : ℝ) * x * Real.goldenRatio_sq

include dims in
private theorem dual_mult (f : Fin 2 ≃ SimpleClass M.carrier)
    (hf : ∀ c i j, moduleActionMatrix ℂ (H.e (generator c)).rep (f i) (f j) = (rank2.N c i j : ℤ))
    (j : Fin 7) (m n : Fin 2) :
    Module.finrank ℂ ((f m).rep ⟶ (e j).rep.obj.toFunctor.obj (f n).rep) = entry j m n := by
  let := finite_model M
  let := M.nonzero
  let := Fintype.ofEquiv (Fin 2) f
  let := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
  let := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
  obtain ⟨hd,nm⟩ := mixedWeight_spec M
  let P (a : Fin 2) := Module.finrank ℂ ((f a).rep ⟶ (e j).rep.obj.toFunctor.obj (f n).rep)
  have d := DualModuleCategory.dimension_evaluation hd M.semisimple M.indecomposable nm
    (mop (e j).rep) (f n).rep
  change mixedWeight M ((e j).rep.obj.toFunctor.obj (f n).rep) =
    fusionFPDim ℂ (mop (e j).rep) * mixedWeight M (f n).rep at d
  rw [dims, ← Frobenius.Local.dim_sum hd M.semisimple, ← f.sum_comp, Fin.sum_univ_two] at d
  simp only [← (M.semisimple _).finrank_simple_swap ℂ] at d
  let x := mixedWeight M (f 0).rep
  let y := mixedWeight M (f 1).rep
  have hy : y = φ * x := (H.weights_two M f hf).1
  have eq : mixedWeight M (f n).rep = if n = 0 then x else y := by fin_cases n <;> rfl
  rw [eq, ← entry_eval j n x y hy] at d
  change (P 0 : ℝ) * x + P 1 * y = _ at d
  have p : (P 0 : ℝ) + P 1 * φ = entry j 0 n + entry j 1 n * φ := by
    apply mul_right_cancel₀ (hd.simple_pos (f 0)).ne'
    change _ * x = _ * x
    rw [hy] at d
    linear_combination d
  have q := GoldenRatio.coeff_nat p
  fin_cases m
  · exact q.1
  · exact q.2

include swap lift dims in
/-- The entries in the off-diagonal block are dimensions of ordinary
natural transformations, even though the target carries a twisted action. -/
theorem joint_mixed_trace (i : Fin 24) (j : Fin 7) :
    Module.finrank ℂ (actionLeft M.carrier (H.e i).rep ⟶
      ((e j).rep.obj.comp U.toModuleFunctor).toFunctor) =
    ∑ m : Fin 2, ∑ n : Fin 2,
      rank2.paths (word i) m n * ((if m = n then Row.r2.a j else 0) + Row.r2.b j * rank2.N s₁ m n) := by
  let := finite_model M
  let := SimpleClass.fintype ℂ M.carrier
  let Y : M.carrier ⥤ M.carrier := ((e j).rep.obj.comp U.toModuleFunctor).toFunctor
  let : Y.Linear ℂ := ModuleFunctor.linearOfAction ℂ ((e j).rep.obj.comp U.toModuleFunctor)
  let : U.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : (e j).rep.obj.toFunctor.Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (e j).rep.property.1
  let : Y.Additive := inferInstanceAs ((e j).rep.obj.toFunctor ⋙ U.toFunctor).Additive
  let X := actionLeft M.carrier (H.e i).rep
  let : X.Additive := Functor.additive_of_preserves_binary_products _
  let eq := Semisimple.componentsLinearEquiv ℂ (split_of_isAlgClosed M.carrier ℂ) M.semisimple X Y
  have left := twisted_mult M F U H swap lift
  obtain ⟨f,hf⟩ := lift
  change Fin 2 ≃ SimpleClass M.carrier at f
  let u : (H.e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  have xp (m n : Fin 2) : Module.finrank ℂ ((f m).rep ⟶ X.obj (f n).rep) =
      rank2.paths (word i) m n := by
    rw [← Triple.product_apply]
    exact Int.ofNat_injective (Model.product_of_action ℂ H.e u H.fusion M.semisimple .r2 f hf i m n)
  have yp (m n : Fin 2) : Module.finrank ℂ ((f m).rep ⟶ Y.obj (f n).rep) = entry j m n :=
    (left ((e j).rep.obj.toFunctor.obj (f n).rep) (f m)).trans
      (dual_mult M e H dims f hf j m n)
  refine eq.finrank_eq.trans ?_
  rw [Module.finrank_pi_fintype, ← f.sum_comp, Finset.sum_comm (f := fun m n =>
    rank2.paths (word i) m n * ((if m = n then Row.r2.a j else 0) + Row.r2.b j * rank2.N s₁ m n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have s := (M.semisimple (Y.obj (f n).rep)).finrank_map_sum ℂ (𝟭 M.carrier) (X.obj (f n).rep)
  rw [← f.sum_comp] at s
  refine s.trans (Finset.sum_congr rfl fun m _ => ?_)
  change _ * Module.finrank ℂ (X.obj (f n).rep ⟶ (f m).rep) = _
  rw [← (M.semisimple _).finrank_simple_swap ℂ, yp, xp, mul_comm]
  rfl

end CatLib.MoritaClassification.HeckeRules
