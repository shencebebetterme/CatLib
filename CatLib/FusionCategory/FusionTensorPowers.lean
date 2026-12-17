/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionRing.BasedRingPowers
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.TensorCategory.Classification
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # Tensor powers and full tensor subcategories of fusion categories -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- EGNO 4.11.3. A strictly positive tensor power of a simple admits a nonzero map from the unit. -/
theorem exists_tensorPower_from_unit (X : C) [Simple X] :
    ∃ (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject X (n+1)), f ≠ 0 := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let B := fusionBasedRingData (C := C) k
  let u := fusionUnitClass (C := C) k
  let i := SimpleClass.of X
  have hui : B.basis u = 1 := fusionClassBasis_unit k
  obtain ⟨n, hn⟩ := B.exists_pos_power_unit_coeff hui i
  have hx : fusionObjectClass k X = B.basis i := by
    rw [← fusionObjectClass_iso k (SimpleClass.repOfIso X), fusionObjectClass_rep]; rfl
  have pow (m : ℕ) : fusionObjectClass k (tensorPowerObject X m) = B.basis i ^ m := by
    induction m with
    | zero =>
      change fusionObjectClass k (𝟙_ C) = _
      rw [← fusionObjectClass_iso k (fusionUnitClassRepIso k), fusionObjectClass_rep, fusionClassBasis_unit, pow_zero]
    | succ m ih => rw [tensorPowerObject, fusionObjectClass_tensor, hx, ih, pow_succ']
  let Y := tensorPowerObject X (n+1)
  have hc : B.basis.repr (fusionObjectClass k Y) u = (Module.finrank k (u.rep ⟶ Y) : ℤ) := by
    change ((fusionClassBasis k).coord u) (∑ j : SimpleClass C, _ • fusionClassBasis k j) = _
    simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_ite, smul_zero, zsmul_one, Int.cast_id, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnz : Module.finrank k (u.rep ⟶ Y) ≠ 0 := by
    intro h
    apply hn
    rw [← pow, ← show Y = tensorPowerObject X (n+1) from rfl, hc, h]
    rfl
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hnz)
  let e := fusionUnitClassRepIso (C := C) k
  exact ⟨n, e.inv ≫ f, fun h => hf (by simpa using congrArg (e.hom ≫ ·) h)⟩

include k in
/-- EGNO 4.11.4. A nonzero full abelian subcategory closed under subquotients and
tensor products contains the unit and both duals of every one of its objects. -/
theorem isTensorSubcategory_of_subquotients_tensor (P : ObjectProperty C)
    (nonzero : ∃ X, P X ∧ ¬ IsZero X)
    (sums : ∀ {n : ℕ} (v : Fin n → C), (∀ i, P (v i)) → P (⨁ v))
    (sub : ∀ {X Y}, IsSubquotientOf X Y → P Y → P X)
    (tensor : ∀ {X Y}, P X → P Y → P (X ⊗ Y)) : IsTensorSubcategory P := by
  classical
  have mono_mem {X Y : C} (f : X ⟶ Y) [Mono f] (h : P Y) : P X :=
    sub ⟨X, f, 𝟙 X, inferInstance, inferInstance⟩ h
  have positive {X : C} (hx : P X) (n : ℕ) : P (tensorPowerObject X (n+1)) := by
    induction n with
    | zero =>
      change P (X ⊗ 𝟙_ C)
      exact mono_mem (ρ_ X).hom hx
    | succ n ih => exact tensor hx ih
  have unit_of (X : C) [Simple X] (hx : P X) : P (𝟙_ C) := by
    obtain ⟨n, f, hf⟩ := exists_tensorPower_from_unit k X
    have := FusionCategory.simpleUnit (C := C) k
    have := mono_of_nonzero_from_simple hf
    exact mono_mem f (positive hx n)
  have unit : P (𝟙_ C) := by
    obtain ⟨Y, hy, hne⟩ := nonzero
    obtain ⟨n, v, hv, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) Y
    by_cases hn : Nonempty (Fin n)
    · let i := hn.some
      have := hv i
      exact unit_of (v i) (mono_mem (biproduct.ι v i ≫ e.inv) hy)
    · exfalso
      apply hne
      apply (IsZero.iff_id_eq_zero _).2
      have eq : 𝟙 (⨁ v) = 0 := biproduct.hom_ext _ _ fun i => (hn ⟨i⟩).elim
      simpa using congrArg (fun f => e.hom ≫ f ≫ e.inv) eq
  have dual_simple (X : C) [Simple X] (hx : P X) : P (ᘁX) ∧ P (Xᘁ) := by
    obtain ⟨n, f, hf⟩ := exists_tensorPower_from_unit k X
    let Y := tensorPowerObject X n
    let E := tensorLeftHomEquiv (𝟙_ C) X (Xᘁ) Y
    let g : Xᘁ ⟶ Y := (ρ_ (Xᘁ)).inv ≫ E.symm f
    have hg : g ≠ 0 := by
      intro h
      have he : E.symm f = 0 := by simpa [g] using congrArg ((ρ_ (Xᘁ)).hom ≫ ·) h
      apply hf
      rw [← E.apply_symm_apply f, he]
      simp [E, tensorLeftHomEquiv]
      rfl
    have := simple_rightDual k X
    have := mono_of_nonzero_from_simple hg
    have hy : P Y := by cases n with
      | zero => exact unit
      | succ m => exact positive hx m
    have hr := mono_mem g hy
    obtain ⟨e⟩ := semisimple_leftDual_iso_rightDual k (IsMultifusionCategory.semisimple (k := k)) X
    exact ⟨mono_mem e.hom hr, hr⟩
  refine ⟨unit, sums, sub, tensor, fun {X} hx => ?_⟩
  obtain ⟨n, v, hv, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  have mem (i : Fin n) : P (v i) := mono_mem (biproduct.ι v i ≫ e.inv) hx
  have duals (i : Fin n) := @dual_simple (v i) (hv i) (mem i)
  let l := hasLeftDualOfBiproduct v e
  let r := hasRightDualOfBiproduct v e
  exact ⟨mono_mem (leftDualIso (LeftRigidCategory.leftDual X).exact l.exact).hom
      (sums _ fun i => (duals i).1),
    mono_mem (rightDualIso (RightRigidCategory.rightDual X).exact r.exact).hom
      (sums _ fun i => (duals i).2)⟩

end CatLib
