/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives.Orbit
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives.Four

/-! # The induced representatives in Table 1

The simple labels of the parabolic, the rank of its module category, and
the full carrier of the included algebra are all specified. We exhibit
the tensor class of bimodules over this included algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Actions SemisimpleModuleModel Representatives
open scoped MonoidalLeftAction Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)

/-- The dual of the induction of a rank-`n` module category on a specified
parabolic. The included algebra has the specified internal end profile. -/
def InducedRepresentative (p : Pair) (n : ℕ) (r : Model) (x : TensorClass.{0} ℂ) : Prop :=
  let := SimpleClass.fintype ℂ C
  ∃ (E : ClosedSimpleClasses ℂ C) (A : Mon E.Category),
    (∀ i, E.mem (H.e i) ↔ i ∈ p.labels) ∧ IsSeparableAlgebraObject A.X ∧
    Module.finrank ℂ (𝟙_ E.Category ⟶ A.X) = 1 ∧
    Nat.card (SimpleClass (RightModules A.X)) = n ∧
    GoldenRatio.HasMultiplicities H.e r.profile (E.property.ι.mapMon.obj A).X ∧
    BimoduleRepresentative (E.property.ι.mapMon.obj A) x

namespace Representatives

variable {e : Row ≃ ↥(moritaClass ℂ C)}
    (rows : ∀ r x, (e r).val = dualClass ℂ C x ↔ r.moduleRank = moduleClassRank x)

include rows in
theorem of_algebra (r : Model) (w : Row) (rank : w.moduleRank = r.rank)
    (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : GoldenRatio.HasMultiplicities H.e r.profile A.X) :
    BimoduleRepresentative A (e w).val := by
  let u : (H.e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  obtain ⟨f,_⟩ := r.action_of_algebra ℂ H.e u H.sd H.fusion A sep obj
  let := RightModules.finiteAbelian ℂ A
  let nz : Nonempty (SimpleClass (RightModules A.X)) := ⟨f r.root⟩
  have conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((obj 0).trans r.profile_unit)
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep conn
  let := bimoduleFusion ℂ A sep irr
  let M : SemisimpleModuleModel.{0} ℂ C :=
    ⟨RightModules A.X,RightModules.semisimple_of_fusion ℂ sep,nz,irr⟩
  refine ⟨sep,conn,nz,?_⟩
  exact (M.dualClass_eq (D := ⟨Bimod A A⟩) (bimoduleMoritaDual ℂ A sep irr)).symm.trans
    ((rows w (moduleClass M)).mpr (rank.trans ((Nat.card_fin _).symm.trans (Nat.card_congr f)))).symm

include rows in
theorem induced {r : Model} {M : SemisimpleModuleModel.{0} ℂ C}
    (hm : H.Lifts M r) (p : Pair) (n : ℕ) (t : Model) (w : Row)
    (rank : w.moduleRank = t.rank) (size : (labels p r).card = n)
    (entries : ∀ i, (if i ∈ p.labels then r.triple.paths (word i) r.root r.root else 0)
      = t.profile i) :
    InducedRepresentative H p n t (e w).val := by
  let := SimpleClass.fintype ℂ C
  let := finite_model M
  let := SimpleClass.fintype ℂ M.carrier
  obtain ⟨g,hg⟩ := hm
  obtain ⟨E,mem⟩ := parabolic_of_labels H.e H.unit H.fusion p.labels p.unit_mem p.closed
  let u : (H.e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  have act (i j) : Module.finrank ℂ ((g j).rep ⟶ (H.e i).rep ⊙ₗ (g r.root).rep) =
      r.triple.paths (word i) j r.root := by
    have q := r.product_of_action ℂ H.e u H.fusion M.semisimple g hg i j r.root
    rw [Triple.product_apply] at q
    exact Nat.cast_injective (R := ℤ) q
  obtain ⟨A,sep,conn,num,mult⟩ := orbit_algebra E M.semisimple (g r.root)
  have obj : GoldenRatio.HasMultiplicities H.e t.profile (E.property.ι.mapMon.obj A).X := by
    intro i
    rw [mult, act]
    by_cases a : i ∈ p.labels <;> simpa only [mem, a, ite_true, ite_false] using entries i
  exact ⟨E,A,mem,sep,conn,num.trans ((orbit_size E M.semisimple p r H.e mem g act).trans size),
    obj,of_algebra H rows t w rank _ (sep.map E.property.ι A.X) obj⟩

end Representatives
end CatLib.MoritaClassification
