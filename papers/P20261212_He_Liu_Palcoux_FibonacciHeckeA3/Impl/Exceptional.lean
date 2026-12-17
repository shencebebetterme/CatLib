/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import CatLib.FusionCategory.Dimension.AlgebraModuleDual

/-! # The dimension obstruction of Corollary 2.2

An equivalence to the source would turn the functor coming from the
odd generator into an endofunctor. An adjoint pair of endofunctors
scales the same positive weight by the same scalar. Thus the dimension
of its adjoint composite would be the square of a dimension in the
exceptional category. The coefficient of `φ` in every such dimension
is divisible by three, excluding `φ²` even without a simplicity test.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {D : Type*} [Category* D] [FusionCategory ℂ D]

/-- In the exceptional category the coefficient of `φ` in the dimension
of any object is a multiple of three. -/
theorem exceptional_dimension {e : Fin 7 ≃ SimpleClass D} (dims : Row.r2.Realizes e) (Y : D) :
    ∃ a b : ℕ, fusionFPDim ℂ Y = a + (3*b : ℕ) * φ := by
  have h := GoldenRatio.dimension_expansion e Row.r2.a Row.r2.b dims Y
  have dvd : 3 ∣ ∑ i, Module.finrank ℂ ((e i).rep ⟶ Y) * Row.r2.b i :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
      ((show ∀ i : Fin 7, 3 ∣ Row.r2.b i by decide +kernel) i) _
  obtain ⟨b,hb⟩ := dvd
  rw [hb] at h
  exact ⟨_,b,h⟩

/-- No object can have the dimension of the putative Fibonacci
endofunctor in §2, or the dimension of the transported odd generator. -/
theorem exceptional_gap {e : Fin 7 ≃ SimpleClass D} (dims : Row.r2.Realizes e) (Y : D) :
    fusionFPDim ℂ Y ≠ φ ∧ fusionFPDim ℂ Y ^ 2 ≠ 2 + 3 * φ := by
  obtain ⟨a,b,h⟩ := exceptional_dimension dims Y
  constructor
  · intro eq
    have := (GoldenRatio.coeff_nat (a := a) (b := 3*b) (c := 0) (d := 1)
      (by rw [← h, eq]; norm_num)).2
    omega
  · intro eq
    have sq : (1 + φ)^2 = 2 + 3 * φ := by linear_combination Real.goldenRatio_sq
    have pos : 0 < 1 + φ := by linarith [Real.goldenRatio_pos]
    have nn : 0 ≤ fusionFPDim ℂ Y := by rw [h]; have := Real.goldenRatio_pos; positivity
    have y : fusionFPDim ℂ Y = 1 + φ := by nlinarith
    have := (GoldenRatio.coeff_nat (a := a) (b := 3*b) (c := 1) (d := 1)
      (by rw [← h, y]; norm_num)).2
    omega

section Adjoint

variable {M : Type*} [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]

/-- An adjunction identifies the two multiplicity matrices up to transpose.
Pairing with the module weights on both sides identifies the scale factors. -/
theorem adjoint_scale (ss : ∀ Y : M, IsFiniteSemisimple Y)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    {F G : M ⥤ M} [F.Additive] [F.Linear ℂ] (adj : F ⊣ G)
    {a b : ℝ} (left : ∀ Y, d (F.obj Y) = a * d Y)
    (right : ∀ Y, d (G.obj Y) = b * d Y) : a = b := by
  have pos : 0 < ∑ i : SimpleClass M, d i.rep ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hd.simple_pos i)) Finset.univ_nonempty
  apply mul_right_cancel₀ pos.ne'
  simp only [Finset.mul_sum, sq, ← mul_assoc, ← left, ← right]
  simp_rw [← Frobenius.Local.dim_sum hd ss (F.obj _),
    ← Frobenius.Local.dim_sum hd ss (G.obj _), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← (LinearAdjunction.homEquiv ℂ adj i.rep j.rep).finrank_eq,
    (ss (G.obj j.rep)).finrank_simple_swap ℂ i]
  ring

end Adjoint

variable (A : Mon C)
local notation "RMod" => RightModules A.X
local notation "Dual" => DualModuleCategory C RMod ℂ
variable (E : D ≌ DualModuleCategory C (RightModules A.X) ℂ) [E.functor.Monoidal] [E.functor.Additive]
    [Nonempty (SimpleClass (RightModules A.X))] (ss : ∀ Y : (RightModules A.X), IsFiniteSemisimple Y)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := (RightModules A.X)))

include ss irr E in
private theorem evaluation_scale (Y : Dual) :
    ∃ X : D, ∀ m : RMod, fusionFPDim ℂ (Y.unmop.obj.toFunctor.obj m).A =
      fusionFPDim ℂ X * fusionFPDim ℂ m.A := by
  refine ⟨E.inverse.obj Y, fun m => ?_⟩
  let ev := ModuleFunctor.forget (C := C) (M := RMod) (N := RMod) ⋙
    (CategoryTheory.evaluation RMod RMod).obj m
  let un := (rightExactModuleFunctor C RMod RMod ℂ).ι ⋙ ev ⋙ (rightModuleMonad A.X).forget
  let iso := un.mapIso ((unmopFunctor _).mapIso (E.counitIso.app Y))
  exact (fusionFPDim_iso ℂ iso.symm).trans
    (DualModuleCategory.fpDim_evaluation_of_equivalence ℂ A E ss irr _ m)

include ss irr E in
/-- Corollary 2.2, inequivalence step. Suppose the dual of the source has
the exceptional spectrum. If the adjoint composite of a functor to another
module category is the canonical object of dimension `2 + 3φ`, then the
two actions cannot be module equivalent. -/
theorem inequivalent_of_odd_generator
    {N : Type*} [Category* N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ]
    {e : Fin 7 ≃ SimpleClass D} (dims : Row.r2.Realizes e)
    (F : RightExactModuleFunctor C RMod N ℂ) (G : RightExactModuleFunctor C N RMod ℂ)
    (adj : F.obj.toFunctor ⊣ G.obj.toFunctor)
    (X : D) (dim : fusionFPDim ℂ X = 2 + 3 * φ)
    (canonical : ∀ m : RMod, G.obj.toFunctor.obj (F.obj.toFunctor.obj m) ≅
      (E.functor.obj X).unmop.obj.toFunctor.obj m) :
    IsEmpty (ModuleEquivalence C N RMod) := by
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ RMod
  refine ⟨fun U => ?_⟩
  let u := U.toFunctor.asEquivalence
  let : U.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ U.toModuleFunctor
  let : U.inverse.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ U.inverse.toModuleFunctor
  let Y : RightExactModuleFunctor C RMod RMod ℂ :=
    ⟨F.obj.comp U.toModuleFunctor, rightExactLinear_comp ℂ RMod F.property
      (G := U.toFunctor) ⟨inferInstanceAs (Limits.PreservesFiniteColimits U.toFunctor), inferInstance⟩⟩
  let Z : RightExactModuleFunctor C RMod RMod ℂ :=
    ⟨U.inverse.toModuleFunctor.comp G.obj, rightExactLinear_comp ℂ RMod
      (F := U.inverse.toFunctor) ⟨inferInstanceAs (Limits.PreservesFiniteColimits U.inverse.toFunctor), inferInstance⟩ G.property⟩
  let : Y.obj.toFunctor.Linear ℂ := Y.property.2
  let : Y.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ Y.property.1
  have ad : Y.obj.toFunctor ⊣ Z.obj.toFunctor := adj.comp u.toAdjunction
  obtain ⟨V, hv⟩ := evaluation_scale A E ss irr (mop Y)
  obtain ⟨W, hw⟩ := evaluation_scale A E ss irr (mop Z)
  have same : fusionFPDim ℂ V = fusionFPDim ℂ W :=
    adjoint_scale ss (RightModules.carrier_isModuleFPDimension ℂ A.X) ad hv hw
  let i := Classical.choice (inferInstance : Nonempty (SimpleClass RMod))
  have iso : Z.obj.toFunctor.obj (Y.obj.toFunctor.obj i.rep) ≅
      (E.functor.obj X).unmop.obj.toFunctor.obj i.rep :=
    G.obj.toFunctor.mapIso (u.unitIso.app (F.obj.toFunctor.obj i.rep)).symm ≪≫ canonical i.rep
  apply (exceptional_gap dims V).2
  apply mul_right_cancel₀ ((RightModules.carrier_isModuleFPDimension ℂ A.X).simple_pos i).ne'
  change fusionFPDim ℂ V ^ 2 * fusionFPDim ℂ i.rep.A = _ * fusionFPDim ℂ i.rep.A
  rw [← dim, sq, mul_assoc, ← hv i.rep, same, ← hw,
    ← DualModuleCategory.fpDim_evaluation_of_equivalence ℂ A E ss irr X i.rep]
  exact fusionFPDim_iso ℂ ((rightModuleMonad A.X).forget.mapIso iso)

end CatLib.MoritaClassification
