/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:18:54 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Fusion
public import CatLib.Models.WZW.SymplecticFour.Condensation
public import CatLib.Models.WZW.SymplecticFour.Positive

/-! # The order-two simple current in `W(sp₆,4)`

The full rectangle `J` is the only nontrivial invertible. Its Casimir
is `48` in the long-root normalization, so its conformal weight is
`48 / (2 * (4 + 4)) = 3`. Condensing `𝟙 ⊞ J` leaves no nontrivial
invertibles among the local modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- Solve the three coroot equations for the Casimir of `4ω₃`. -/
theorem rectangle_casimir : rectangle.casimir = 48 := by
  have a := rectangle.vector_system 0
  have b := rectangle.vector_system 1
  have c := rectangle.vector_system 2
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_three, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.C, Matrix.of_apply, rectangle] at a b c ⊢
  linarith

theorem rectangle_twist : rectangle.twist = 1 := by
  rw [Weight.twist, rectangle_casimir, DynkinType.dualCoxeter_C]
  convert Complex.exp_int_mul_two_pi_mul_I 3 using 2
  push_cast
  ring

private theorem trivial_twist {t : DynkinType} {k : ℕ} (m : Model t k) (a : Weight t k)
    (h : a.twist = 1) :
    (RibbonCategory.ribbon (C := m.C)).θ.hom.app (m.labels a).rep = 𝟙 _ := by
  let e := m.repIso a
  apply (cancel_mono e.hom).mp
  have ht := (RibbonCategory.ribbon (C := m.C)).θ.hom.naturality e.hom
  simpa only [Functor.id_map, Functor.id_obj, m.twist, h, one_smul, Category.comp_id, Category.id_comp]
    using ht.symm

/-- The positive WZW twist on the actual simple current is trivial. -/
theorem J_twist : (RibbonCategory.ribbon (C := S)).θ.hom.app J.rep = 𝟙 _ := by
  unfold J labels S W
  exact trivial_twist _ _ rectangle_twist

/-- The WZW pivotal dimensions on `S` are Frobenius–Perron dimensions. -/
theorem S_positive : FusionCenter.PositiveRibbon (RibbonCategory.ribbon (C := S)) :=
  quantumModel_positive (.C 3) 4

/-- Closing the Drinfeld isomorphism of `J` gives the scalar one. -/
theorem J_drinfeld : FusionCenter.quantumDimension ℂ (drinfeldIso J.rep).hom = 1 :=
  S_positive.drinfeld_eq_one J J_fpDim J_twist

/-- The order-two simple current is a boson. -/
theorem J_self : (β_ J.rep J.rep).hom = 𝟙 _ :=
  S_positive.self_braiding_eq_id J J_fpDim J_twist

/-- The unit and the full rectangle exhaust the invertible simple classes. -/
theorem invertible_iff (i : SimpleClass S) :
    IsTensorInvertible i.rep ↔ i = fusionUnitClass ℂ ∨ i = J := by
  constructor
  · intro inv
    by_contra! h
    have h' := two_lt_fpDim i h.1 h.2
    rw [fusionFPDim_rep_of_invertible ℂ i inv] at h'
    norm_num at h'
  · rintro (rfl | rfl)
    · exact isTensorInvertible_unit.of_iso (fusionUnitClassRepIso ℂ).symm
    · exact J_invertible

/-- The unique nonunit simple current has order two. -/
theorem J_square : Nonempty (J.rep ⊗ J.rep ≅ 𝟙_ S) := by
  let : Simple (J.repᘁ : S) := simple_rightDual ℂ J.rep
  let : Simple (𝟙_ S) := FusionCategory.simpleUnit ℂ
  let := (J_invertible.pairing_isIso (J.repᘁ : S)).2
  let pair := (asIso (η_ J.rep (J.repᘁ : S))).symm
  let i := SimpleClass.of (J.repᘁ : S)
  let e : i.rep ≅ (J.repᘁ : S) := SimpleClass.repOfIso _
  have hi : fusionFPDim ℂ i.rep = 1 := by
    rw [fusionFPDim_iso ℂ e, fusionFPDim_dual_rep, J_fpDim]
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [hi, one_pow])
  rcases (invertible_iff i).mp inv with h | h
  · let unit : i.rep ≅ 𝟙_ S := (eqToIso (congrArg SimpleClass.rep h)) ≪≫ fusionUnitClassRepIso ℂ
    let bad := (ρ_ J.rep).symm ≪≫ whiskerLeftIso J.rep (unit.symm ≪≫ e) ≪≫ pair
    exact (J_ne_unit ((SimpleClass.of_rep J).symm.trans (SimpleClass.of_eq_iff.mpr ⟨bad⟩))).elim
  · exact ⟨whiskerLeftIso J.rep (eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ e) ≪≫ pair⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The regular object of the order-two subcategory has FP dimension two. -/
theorem regular_fpDim {A : S} (e : A ≅ (𝟙_ S) ⊞ J.rep) : fusionFPDim ℂ A = 2 := by
  let := Fintype.ofEquiv Label labels
  refine (fusionFPDim_iso ℂ e).trans
    ((fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ S) J.rep) biprod.total).trans ?_)
  rw [fusionFPDim_unit, J_fpDim, one_add_one_eq_two]

/-- In the local category for any connected étale structure on `𝟙 ⊞ J`,
each tensor invertible is isomorphic to the regular module. -/
theorem local_invertible_unit (A : S) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (e : A ≅ (𝟙_ S) ⊞ J.rep) :
    letI := h.1.1
    ∀ M : LocalModules A, IsTensorInvertible M → Nonempty (M ≅ 𝟙_ (LocalModules A)) := by
  refine LocalModules.invertible_unit_of_small_simples ℂ A h ?_
  intro i hi
  rw [regular_fpDim e] at hi
  have cases : i = fusionUnitClass ℂ ∨ i = J := by
    by_contra! bad
    exact (two_lt_fpDim i bad.1 bad.2).not_ge hi
  refine ⟨(invertible_iff i).mpr cases, ?_⟩
  rcases cases with rfl | rfl
  · let f := (fusionUnitClassRepIso (C := S) ℂ).hom ≫ biprod.inl ≫ e.inv
    exact ⟨f, fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero f z)⟩
  · let f : J.rep ⟶ A := biprod.inr ≫ e.inv
    exact ⟨f, fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero f z)⟩

end CatLib.WZW.SymplecticFour
