/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.MixedCharacter
public import CatLib.TensorCategory.Module.MoritaRegularTarget
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Mixed
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedTwo
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Rules
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Table

/-! # The actual action on a mixed pair of rank-two modules

The categorical comparison identifies every trace on the mixed
category with the corresponding regular trace. In particular it gives
the trace 27 used by the rank-two enumeration.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory Actions HeckeRules FusionCenter
open scoped goldenRatio MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
attribute [local instance] mixedAbelian mixedFinite mixedFusion mixedLinear centerRigid fusionCategory_center

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (M N T : SemisimpleModuleModel.{u} ℂ C)

local notation "K" => RightExactModuleFunctor C M.carrier N.carrier ℂ
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ

namespace HeckeRules

/-- The comparison of the original module with its actual reverse dual. -/
def mixedComparison : MoritaDualEquivalence (C := C) («D» := D) ℂ M.carrier := by
  let E := mopMopEquivalence (RightExactModuleFunctor C M.carrier M.carrier ℂ)
  let : E.functor.Linear ℂ := { map_smul _ _ := rfl }
  exact MoritaDualEquivalence.ofEndEquivalence ℂ E

/-- Two equivalent mixed actions come from equivalent module categories. -/
def reflect_mixed
    (E : ModuleEquivalence D K (RightExactModuleFunctor C M.carrier T.carrier ℂ)) :
    ModuleEquivalence C N.carrier T.carrier := by
  let := finite_model M
  let := finite_model N
  let := finite_model T
  let m := Classical.choice M.nonzero
  exact reflectModuleEquivalence ℂ (HeckeCenter.exactAction M) (HeckeCenter.exactAction N)
    (HeckeCenter.exactAction T) (faithful_of_nonzero ℂ ⟨m.rep, Simple.not_isZero m.rep⟩) E

end HeckeRules

namespace HeckeCenter
variable (H : HeckeRules C) (h : HeckeCenter C) {M N T}

/-- The central column for a rank-two module is fixed without a choice of shading. -/
theorem rank_two_column (hm : H.Lifts M .r2) :
    (h.partner M).m = candidate 2 1 := by
  let := finite_model M
  let := SimpleClass.fintype ℂ M.carrier
  apply (h.partner M).fixed.heckeRank_two_iff.mp
  rw [h.heckeRank_partner H M, Nat.card_eq_fintype_card, hm.card]
  rfl

local instance twoRigid : RigidCategory D := (mixedFusion M).rigid

include h in
/-- The numerical and categorical data for the mixed module over the
reverse dual, including the scale of each simple functor. -/
theorem mixed_data [Fintype (SimpleClass K)] (hm : H.Lifts M .r2) (hn : H.Lifts N .r2)
    (e : Fin 7 ≃ SimpleClass D) (tb : categoryTable ℂ e = Exceptional.based) :
    ∃ L : MixedTwo.Mixed e K, ∀ (F : K) (m : M.carrier),
      mixedWeight N (F.obj.toFunctor.obj m) = L.d F * mixedWeight M m := by
  let := finite_model M
  let := finite_model N
  let := M.nonzero
  let := N.nonzero
  let := Fintype.ofEquiv (Fin 7) e
  let (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (actionLeft_exact X).2
  let (X : C) : PreservesFiniteColimits (actionLeft N.carrier X) := (actionLeft_exact X).2
  have vm := h.rank_two_column H hm
  have vn := h.rank_two_column H hn
  have eq (b : SimpleClass (Center C)) :
      Module.finrank ℂ (𝟙_ (DualModuleCategory C N.carrier ℂ) ⟶
        centralActionObj (M := N.carrier) ℂ b.rep) =
      Module.finrank ℂ (𝟙_ (DualModuleCategory C M.carrier ℂ) ⟶
        centralActionObj (M := M.carrier) ℂ b.rep) := by
    obtain ⟨i, rfl⟩ := h.e.surjective b
    rw [← h.partner_m, ← h.partner_m, vm, vn]
  have tr := ActionProjection.mixed_character ℂ M.semisimple N.semisimple M.indecomposable
    N.indecomposable eq (e 6).rep
  rw [← e.sum_comp] at tr
  have reg : ∑ j, categoryTable ℂ e 6 j j = 27 := by
    rw [tb]
    norm_num [Fin.sum_univ_succ, Exceptional.based]
  have trace : (MixedTwo.matrices (M := K) e 6).trace = 27 := by
    unfold MixedTwo.matrices Matrix.trace
    simp only [Matrix.diag_apply, moduleActionMatrix, ← Nat.cast_sum]
    exact_mod_cast tr.trans reg
  have card : Fintype.card (SimpleClass K) = 7 := by
    rw [← Nat.card_eq_fintype_card, h.mixed M N, vm, vn]
    exact ((show IsFixed (candidate 2 1) from vm ▸ (h.partner M).fixed).dualRank_seven_iff.mpr (.inr rfl))
  obtain ⟨ss, _, irr⟩ := mixedSemisimple M N
  obtain ⟨w, hw, nw, ratio, p, val⟩ := H.mixed_two hm hn
  exact ⟨⟨ss, irr, card, trace, w, hw, nw, p, val⟩, ratio⟩

end HeckeCenter
end CatLib.MoritaClassification
