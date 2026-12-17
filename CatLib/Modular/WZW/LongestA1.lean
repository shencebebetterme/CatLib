/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:16:33 +08:00
-/
module

public import CatLib.Modular.WZW.LongestCrossing

/-! # The longest-word operator specializes to the A₁ crossing -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig WeightModule.Weyl
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => DynkinType.A 1 le_rfl

theorem longestWord_A1 : (A₁).longestWord = [0] := by
  let : Unique (A₁).PositiveRoot := (A₁).positiveRootUnique rfl
  let : Fintype (A₁).PositiveRoot := (A₁).positiveRootFintype
  have hc : Fintype.card (A₁).PositiveRoot = (A₁).positiveCount :=
    @Set.fintypeCard_eq_ncard _ {i | ((A₁).base ℝ).IsPos i} (A₁).positiveRootFintype
  have e := (A₁).longestWord_length
  rw [← hc, Fintype.card_unique] at e
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp e
  rw [ha, Subsingleton.elim a 0]

theorem longestAction_A1 (k : ℕ) : (A₁).LongestAction k := by
  intro i
  rw [longestWord_A1, Subsingleton.elim i 0]
  refine ⟨0,rfl,fun a => WeightModule.reflectedDegree_self 0 a,?_⟩
  intro X hX s n x
  exact (Transfers.nil hX 0).opposite s n x

/-- Even the underlying linear map agrees with the original single-root construction. -/
theorem longestSwap_A1 {k : ℕ} {X Y : (A₁).WeightModules k}
    (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights) :
    longestSwap hX hY = (A₁).rootSwap k 0 X Y := by
  apply LinearEquiv.ext
  intro z
  rw [longestSwap, longestWord_A1, LinearEquiv.trans_apply, factors_cons, factors_nil,
    LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem longestCrossing_A1 (k : ℕ) (X Y : (A₁).TypeOneModules k) :
    ((longestAction_A1 k).crossing X Y).hom.hom = (crossingA1 k X.obj Y.obj).hom := by
  apply WeightModule.hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun z => DFunLike.congr_fun (longestSwap_A1 X.property Y.property) z)

end CatLib.WZW.DynkinType
