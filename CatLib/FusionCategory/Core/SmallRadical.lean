/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:21:44 +08:00
-/
module

public import CatLib.FusionCategory.Core.Characteristic
public import CatLib.FusionCategory.Grading.WeakIntegrality
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # The pointed radical and the dimensions of noninvertible simples -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} {C : Type (u+1)} [Field k] [IsAlgClosed k] [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
local notation "P" => invertibles k C
local notation "R" => (invertibles k C).centralizer
local notation "E" => invertibles k C ⊓ (invertibles k C).centralizer


set_option maxHeartbeats 850000

attribute [local instance] finiteSub subBraided
variable [CharZero k]
local notation "U" => (fusionUniversalGrading k C).neutralClasses
local notation "W" => (⊤ : ClosedSimpleClasses k C).centralizer

theorem WeaklyAnisotropic.radical (w : WeaklyAnisotropic k C) :
    (E).fpDim ≤ 2 := by
  let p := characteristic_invertibles (C := C) (k := k)
  by_contra! big
  have ex : ¬ ∀ T : Sub, T ≤ (E) → T.Tannakian → T = ⊥ :=
    fun h => big.not_ge (radical_bound h)
  push Not at ex
  obtain ⟨T,h,t,ne⟩ := ex
  apply socle_ne h t ne
  apply w _ (p.inf p.centralizer).socle
  apply socle_tannakian
  intro A B a b
  exact a.1.1.trans (pointed_radical_symmetric.trans (centralizer_antitone b.1.1))

variable (w : WeaklyAnisotropic k C) (weak : IsWeaklyGroupTheoreticalFusion k C)

include w weak in
theorem WeaklyAnisotropic.adjoint_le : (U) ≤ (E) := by
  have eq : (U).property = (⊤ : Sub).adjoint.property := by
    rw [property_adjoint,property_top,← fusionUniversalGrading_neutral k C]
    rfl
  have le : (U) ≤ integralClasses k C := by
    apply (property_le_iff ..).mp
    rw [eq,property_adjoint,property_top]
    exact weak.weaklyIntegral.adjoint_le_integral k
  exact le_inf (le.trans ((integralClasses k C).pointed_iff_le_invertibles.mp
    (w.integral_pointed weak))) (((property_le_iff ..).mp eq.le).trans adjoint_le_pointed_centralizer)

include w weak in
theorem WeaklyAnisotropic.square_two (X : C) [Simple X] (n : ¬ IsTensorInvertible X) :
    fusionFPDim k X ^ 2 = 2 := by
  have le := (simple_sq_le_universal (k := k) (SimpleClass.of X)).trans
    ((strictMono_fpDim.monotone (w.adjoint_le weak)).trans w.radical)
  rw [fusionFPDim_iso k (SimpleClass.repOfIso X)] at le
  obtain ⟨a,pos,eq⟩ := weak.weaklyIntegral.simple_fpDim_sqrt k X
  have sq : fusionFPDim k X ^ 2 = a := by rw [eq,Real.sq_sqrt (by positivity)]
  have ne := mt (simple_invertible_iff_fpDim_sq_one k X).mpr n
  rw [sq] at ne le ⊢
  have : a ≤ 2 := by exact_mod_cast le
  have : a ≠ 1 := by exact_mod_cast ne
  exact_mod_cast (show a = 2 by omega)

include w weak in
theorem WeaklyAnisotropic.generalized (np : ¬ IsPointedTensorCategory (C := C)) :
    HasGeneralizedTambaraYamagamiRules C :=
  generalizedTambaraYamagami_of_fpDim_sq_two k np (fun X _ => w.square_two weak X)

include w weak in
theorem WeaklyAnisotropic.radical_eq (np : ¬ IsPointedTensorCategory (C := C)) :
    (E) = (U) := by
  refine ((w.adjoint_le weak).eq_of_not_lt ?_).symm
  intro h
  have ex : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
    by_contra! all
    exact np (fun X _ => (all (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X))
  obtain ⟨i,hi⟩ := ex
  have lt := (simple_sq_le_universal (k := k) i).trans_lt ((strictMono_fpDim h).trans_le w.radical)
  rw [w.square_two weak _ hi] at lt
  exact lt.false

end CatLib.ClosedSimpleClasses
