/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:56:35 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistMonoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistEvaluation
public import CatLib.HopfAlgebra.FiniteModuleRep.FiberTransport
public import CatLib.TensorCategory.Reconstruction.Quasi.Twist

/-! # Recovering a bialgebra twist from a forgetful tensor structure (EGNO 5.14.4)

By the regular representation calculation and EGNO 1.8.15, any natural
invertible tensor comparison is the action of a unique invertible two-tensor.
The unitor and associativity axioms give precisely normalization and (5.30).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FiberEnd Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H] [FiniteDimensional k H]
local notation "U" => forget k H
local notation "E" => endAlgEquivOfLarge k H

private def standardComparison : QuasiFiberStructure k U :=
  (isFiberFunctor k H).quasiFiberStructure

/-- Any strong monoidal structure on the forgetful functor gives a unit in the
tensor square. Here only naturality and invertibility of the tensorator are used. -/
theorem exists_tensorator_unit (m : (U).Monoidal) :
    letI := m
    ∃ J : (H ⊗[k] H)ˣ, ∀ X Y : FiniteModuleRep k H, (μ U X Y).hom = X.tensorAction Y J.val := by
  let := finiteAbelianOfLarge k H
  let L := standardComparison k H
  let := m
  let M := (isFiberFunctor k H : IsFiberFunctorBase k U).quasiFiberStructure
  let e := Algebra.TensorProduct.congr E E
  let T := quasiTwist k U L M
  let J := Units.mapEquiv e.symm.toMulEquiv T
  have hj : TensorProduct.map (E).toLinearMap (E).toLinearMap J.val = T.val :=
    e.apply_symm_apply T.val
  refine ⟨J, fun X Y => TensorProduct.ext' fun x y => ?_⟩
  have h := quasiTwist_apply k U L M (X := X) (Y := Y) x y
  rw [← hj, TensorProduct.map_map, endEvaluation_comp_endAlgEquivOfLarge,
    endEvaluation_comp_endAlgEquivOfLarge] at h
  exact h.symm.trans (X.tensorAction_apply_tmul Y J.val x y).symm

omit [FiniteDimensional k H] in
private theorem eval_unit_one : (unit k H).eval (1 : k) = counit (R := k) := by
  ext a
  exact mul_one (counit (R := k) a)

/-- Trivial action on the unit in the first factor detects the left normalization. -/
theorem counit_left_of_unit_action (p : H ⊗[k] H)
    (h : ∀ X : FiniteModuleRep k H, (unit k H).tensorAction X p = 1) :
    TensorProduct.lid k H ((counit (R := k)).rTensor H p) = 1 := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  suffices e : (counit (R := k)).rTensor H p = (1 : k) ⊗ₜ[k] (1 : H) by
    rw [e, TensorProduct.lid_tmul, one_smul]
  apply (TensorProduct.map_bijective (LinearEquiv.refl k k).bijective hx).injective
  change TensorProduct.map LinearMap.id (X.eval x)
    (TensorProduct.map (counit (R := k)) LinearMap.id p) = _
  rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, ← eval_unit_one]
  erw [← tensorAction_apply_tmul, h, TensorProduct.map_tmul, eval_apply, map_one X.ρ]
  rfl

/-- Trivial action on the unit in the second factor detects the right normalization. -/
theorem counit_right_of_unit_action (p : H ⊗[k] H)
    (h : ∀ X : FiniteModuleRep k H, X.tensorAction (unit k H) p = 1) :
    TensorProduct.rid k H ((counit (R := k)).lTensor H p) = 1 := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  suffices e : (counit (R := k)).lTensor H p = (1 : H) ⊗ₜ[k] (1 : k) by
    rw [e, TensorProduct.rid_tmul, one_smul]
  apply (TensorProduct.map_bijective hx (LinearEquiv.refl k k).bijective).injective
  change TensorProduct.map (X.eval x) LinearMap.id
    (TensorProduct.map LinearMap.id (counit (R := k)) p) = _
  rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, ← eval_unit_one]
  erw [← tensorAction_apply_tmul, h, TensorProduct.map_tmul, eval_apply, map_one X.ρ]
  rfl



/-- The associativity axiom of the forgetful tensorator detects the twist equation. -/
theorem twist_cocycle_of_monoidal (m : (U).Monoidal) (p : H ⊗[k] H)
    (h : letI := m
      ∀ X Y : FiniteModuleRep k H, (μ U X Y).hom = X.tensorAction Y p) :
    (comul (R := k)).lTensor H p * ((1 : H) ⊗ₜ[k] p) =
      TensorProduct.assoc k H H H ((comul (R := k)).rTensor H p * (p ⊗ₜ[k] (1 : H))) := by
  let := m
  refine tripleAction_ext k H fun X Y Z => LinearMap.ext fun z => ?_
  let α₀ := TensorProduct.assoc k X.V Y.V Z.V
  obtain ⟨t, rfl⟩ := α₀.surjective z
  rw [← twist_right_path, ← twist_left_path]
  have hc := congrArg (fun f => ModuleCat.Hom.hom f t)
    (Functor.LaxMonoidal.associativity U X Y Z)
  change α₀ ((μ U (X ⊗ Y) Z).hom (((μ U X Y).hom.rTensor Z.V) t)) =
    (μ U X (Y ⊗ Z)).hom (((μ U Y Z).hom.lTensor X.V) (α₀ t)) at hc
  erw [h, h, h, h] at hc
  exact hc.symm

/-- A tensor structure on the forgetful functor whose unit map is the identity
is the action of a normalized bialgebra twist. -/
theorem exists_twist (m : (U).Monoidal) (hε : letI := m
    ε U = 𝟙 _) :
    letI := m
    ∃ J : (H ⊗[k] H)ˣ, IsBialgebraTwist k J ∧
      ∀ (X Y : FiniteModuleRep k H) (t : X.V ⊗[k] Y.V), (μ U X Y).hom t = X.tensorAction Y J.val t := by
  let := m
  obtain ⟨J, h⟩ := exists_tensorator_unit k H m
  refine ⟨J, ⟨?_, ?_, twist_cocycle_of_monoidal k H m J.val h⟩,
    fun X Y t => LinearMap.congr_fun (h X Y) t⟩
  · refine counit_left_of_unit_action k H J.val fun X => ?_
    have l := left_unitality U X
    rw [hε, MonoidalCategory.id_whiskerRight, Category.id_comp] at l
    have hl : μ U (𝟙_ _) X = 𝟙 _ := by
      apply (cancel_mono ((U).map (λ_ X).hom)).mp
      rw [Category.id_comp]
      exact l.symm
    exact (h _ X).symm.trans (congrArg ModuleCat.Hom.hom hl)
  · refine counit_right_of_unit_action k H J.val fun X => ?_
    have r := right_unitality U X
    rw [hε, MonoidalCategory.whiskerLeft_id, Category.id_comp] at r
    have hr : μ U X (𝟙_ _) = 𝟙 _ := by
      apply (cancel_mono ((U).map (ρ_ X).hom)).mp
      rw [Category.id_comp]
      exact r.symm
    exact (h X _).symm.trans (congrArg ModuleCat.Hom.hom hr)

end CatLib.FiniteModuleRep
