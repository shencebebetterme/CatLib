/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:53:37 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Symmetry
public import CatLib.FusionCategory.Pointed.Braided.RegularQuotient
public import CatLib.Classification.Modular.Pointed.Models
import CatLib.FusionCategory.Pointed.Braided.MugerCentre.Properties
import CatLib.Modular.MugerNondegeneracy
import CatLib.TensorCategory.CentralizerFunctor

/-! # Actual function-algebra quotients for the dihedral rule

The choice of representation embedding does not affect the pointed
quotient. Its quadratic form is the doublet twist up to inversion,
and its braiding is nondegenerate precisely in the nonsymmetric cases.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory TensorCategory LowRankPointed GeneralizedDihedral
open PointedBraiding AbelianThreeCocycle Deequivariantization ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

abbrev Base (t : Fin 3) := RibbonModel (cocycle t)

theorem base_iff (s t : Fin 3) : IsBraidedEquivalent ℂ (Base s) (Base t) ↔ s = t := by
  rw [isBraidedEquivalent_iff_nonempty,
    braided_equivalent_iff_simple_isometry ℂ (x := RibbonModel.line (cocycle s))
      (y := RibbonModel.line (cocycle t)) (line_groupOfSimples (cocycle s))
      (line_groupOfSimples (cocycle t)) (q := fun a => (cocycle s).val.2 a a)
      (q' := fun a => (cocycle t).val.2 a a) (self_line _) (self_line _)]
  constructor
  · rintro ⟨f,h⟩
    refine separated s t (fun a => ⟨f a,h a⟩) (fun b => ⟨f.symm b,?_⟩)
    have u := h (f.symm b)
    rw [f.apply_symm_apply] at u
    exact u.symm
  · rintro rfl
    exact ⟨MulEquiv.refl _,fun _ => rfl⟩

theorem base_nondegenerate_iff (t : Fin 3) : IsMugerNondegenerate (Base t) ↔ t ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) t
  · let := AdmitsFusion.ofExisting ℂ (Base 0)
    rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate,
      (show IsGroupOfSimples (RibbonModel.line (cocycle 0)) from line_groupOfSimples _).hasTrivialMugerCenter_iff_radical
        (q := fun a => (cocycle 0).val.2 a a) (self_line _)]
    refine ⟨fun h _ => ?_,fun ne => (ne rfl).elim⟩
    exact (by decide +kernel : Cyclic.gen 5 ≠ 1) (h _ (fun _ => by simp [zero_form]))
  · refine iff_of_true ?_ (Fin.succ_ne_zero _)
    unfold Base
    rw [cocycle_succ]
    exact Label.nondegenerate ⟨.cyclicFive,i⟩

private theorem prime : (Nat.card Two).Prime := by rw [card_two]; decide

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repD10.table)

include h

private theorem mass [Fintype (SimpleClass C)] :
    (invertibles ℂ C).fpDim = Nat.card Two := by rw [pointed_mass h,card_two]; norm_num

theorem embedding :
    ∃ (F : FDRep ℂ Two ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
      (_ : F.Full) (_ : F.Faithful), (∀ V X, Centralizes X (F.obj V)) ∧
        F.essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  rw [← invertibles_property ℂ C]
  exact prime_embedding Two prime _ (transparent h) (pointed_tannakian h) (mass h)

variable (F : FDRep ℂ Two ⥤ C) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]

theorem embedding_image [F.Monoidal] : F.essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  exact IsometricAction.embedding_image Two (dims h) prime (mass h) F

theorem embedding_central [F.Monoidal] : ∀ V X, Centralizes X (F.obj V) := by
  let := SimpleClass.fintype ℂ C
  exact IsometricAction.embedding_central Two (dims h) prime (mass h) (transparent h) F

variable [F.Braided]

theorem regular_quotient :
    letI := braidedFusion F (embedding_central h F)
    IsBraidedEquivalent ℂ (Modules F) (Base (parameter h)) := by
  let := SimpleClass.fintype ℂ C
  let := braidedFusion F (embedding_central h F)
  obtain ⟨t,q,E⟩ := IsometricAction.regular_quotient action
    (dims h) prime (mass h) (transparent h) (by rw [total h,card_two,card_five]; norm_num)
    (by intro D _ _ J _ _ dom d; exact quotient_pointed d) marks F
  rw [(braided_iff_parameter h t).mp E,isBraidedEquivalent_iff_nonempty]
  exact q

theorem regular_quotient_iff (r : RibbonStructure C) (t : Fin 3) :
    letI := braidedFusion F (embedding_central h F)
    IsBraidedEquivalent ℂ (Modules F) (Base t) ↔ HasPhase t (FusionCenter.twistScalar ℂ r (e 2)) := by
  let := braidedFusion F (embedding_central h F)
  constructor
  · intro ht
    have eq := (base_iff _ _).mp ((regular_quotient h F).symm.trans ht)
    exact eq ▸ has_phase h r
  · intro w
    rw [w.unique (has_phase h r)]
    exact regular_quotient h F

theorem regular_nondegenerate_iff :
    letI := braidedFusion F (embedding_central h F)
    IsMugerNondegenerate (Modules F) ↔ ¬ ∀ X Y : C, Centralizes X Y := by
  let := braidedFusion F (embedding_central h F)
  rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate,
    (regular_quotient h F).hasTrivialMugerCenter_iff,hasTrivialMugerCenter_iff_isMugerNondegenerate,
    base_nondegenerate_iff,symmetric_iff_zero h]

end CatLib.RankFour.RepD10
