/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Theorems
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Rules

/-! # Bimodule representatives of the exceptional and rank-four rows

The algebra of §8 is used on the principal category itself. We pull back
its action along the equivalence with the dual of the given rank-two module.
This retains the actual category of bimodules as the Morita partner.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open SemisimpleModuleModel Actions DualModuleCategory Frobenius.Local HeckeRules ModuleInternalHom
open scoped MonoidalLeftAction goldenRatio Classical
attribute [local instance] mixedFusion mixedAbelian mixedLinear mixedFinite Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- An explicit representative in the tensor class, with its usual relative
tensor product over a connected separable algebra. -/
def BimoduleRepresentative {P : Type} [Category.{0} P] [FusionCategory ℂ P]
    (B : Mon P) (x : TensorClass.{0} ℂ) : Prop :=
  ∃ (sep : IsSeparableAlgebraObject B.X) (conn : Module.finrank ℂ (𝟙_ P ⟶ B.X) = 1)
    (_ : Nonempty (SimpleClass (RightModules B.X))),
    let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ B.X sep conn
    let := bimoduleFusion ℂ B sep irr
    (⟨Bimod B B⟩ : FusionModel.{0,0,0} ℂ).tensorClass = x

namespace Representatives
section Transport
variable {P D K : Type} [Category.{0} D] [FusionCategory ℂ D] [Category.{0} P]
    [FusionCategory ℂ P] [Category.{0} K] [Abelian K] [Linear ℂ K]
    [MonoidalLeftAction D K] [LinearModuleCategory D K ℂ]
    [Fintype (SimpleClass K)] [Nonempty (SimpleClass K)]
    {d : K → ℝ} (hd : IsModuleFPDimension (C := D) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := D) (M := K))
    (ss : ∀ Y : K, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass K, d i.rep ^ 2) = fusionGlobalFPDim (C := D) ℂ)

include hd irr ss norm in
theorem square (F : D ⥤ P) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (B : Mon P) :
    let := RestrictAction.action F (RightModules B.X)
    ∀ T : ModuleEquivalence D (RightModules B.X) K,
      d (T.toFunctor.obj (RightModules.regular B.X)) ^ 2 = fusionFPDim ℂ B.X := by
  intro _ T
  let := RestrictAction.linear (M := RightModules B.X) F ℂ
  let R := RightModules.regular B.X
  let n := T.toFunctor.obj R
  obtain ⟨A,⟨q⟩⟩ := ModuleInternalHom.exists_rep (C := D) ℂ n n
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ P
  let : (actionRight D n).Additive := Functor.additive_of_preserves_binary_products _
  let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : T.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ T.toModuleFunctor
  let e := SimpleClass.equivOfEquivalence F.asEquivalence
  rw [← internalEnd_fpDim hd irr ss norm q, fusionFPDim_sum_simples, fusionFPDim_sum_simples,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let u : (e i).rep ≅ F.obj i.rep := SimpleClass.mapRepIso F i
  rw [(actingHomLinearEquiv ℂ q i.rep).finrank_eq, fusionFPDim_iso ℂ u,
    fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm,
    (Linear.homCongr ℂ u (Iso.refl B.X)).finrank_eq]
  let E := LinearEquiv.ofBijective (T.toFunctor.mapLinearMap ℂ (X := i.rep ⊙ₗ R) (Y := R))
    ⟨T.toFunctor.map_injective,T.toFunctor.map_surjective⟩
  refine congrArg (fun r : ℕ => (r : ℝ) * fusionFPDim ℂ i.rep) ?_
  exact (Linear.homCongr ℂ (Functor.LeftLinear.μₗIso T.toFunctor i.rep R)
    (Iso.refl n)).finrank_eq.trans (E.finrank_eq.symm.trans
      (LinearAdjunction.homEquiv ℂ (rightModuleMonad B.X).adj (F.obj i.rep) R).finrank_eq.symm)

end Transport
variable {C P : Type} [Category.{0} C] [FusionCategory ℂ C] [Category.{0} P] [FusionCategory ℂ P]
    (H : HeckeRules C) (h : HeckeCenter C) {M : SemisimpleModuleModel.{0} ℂ C}

local instance mixedRigid (A : SemisimpleModuleModel.{0} ℂ C) :
    RigidCategory (DualModuleCategory C A.carrier ℂ)ᴹᵒᵖ := (mixedFusion A).rigid

include h H in
theorem four (hm : H.Lifts M .r2)
    (t : MoritaDualEquivalence (C := C) (D := P) ℂ M.carrier)
    (B : Mon P) (sep : IsSeparableAlgebraObject B.X) (conn : Module.finrank ℂ (𝟙_ P ⟶ B.X) = 1)
    (dim : fusionFPDim ℂ B.X = 4 + 6*φ)
    (six : Nat.card (SimpleClass (RightModules B.X)) = 6) :
    ∃ N : SemisimpleModuleModel.{0} ℂ C, H.Lifts N .r4 ∧
      BimoduleRepresentative B N.partner.tensorClass := by
  let := finite_model M
  let := RightModules.finiteAbelian ℂ B
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ B.X sep conn
  let nz := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (SimpleClass (RightModules B.X)))).1
  let := bimoduleFusion ℂ B sep irr
  let F := t.reverseEquivalence.inverse
  let := t.reverseEquivalence.inverseMonoidal
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F.Linear ℂ := inferInstanceAs (t.reverseEquivalence.inverse.Linear ℂ)
  let := RestrictAction.action F (RightModules B.X)
  let T := MoritaDualEquivalence.restrictAlong F (bimoduleMoritaDual ℂ B sep irr)
  obtain ⟨N,⟨E⟩,⟨W⟩⟩ := SemisimpleModuleModel.moritaPreimage (C := C) (k := ℂ) M.semisimple M.nonzero
    (R := RightModules B.X) (L := Bimod B B) (RestrictAction.linear (M := RightModules B.X) F ℂ)
      (RestrictAction.exact F (RightModules.exactAction_of_separable ℂ B.X sep)) T
  refine ⟨N,?_,sep,conn,nz,(N.dualClass_eq (D := ⟨Bimod B B⟩) W).symm⟩
  have count := (Nat.card_congr
    (SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence.symm)).trans six
  have two : (h.partner M).m = candidate 2 1 :=
    (h.partner M).fixed.heckeRank_two_iff.mp ((h.heckeRank_partner H M).trans hm.natCard)
  rw [h.mixed, two] at count
  rcases (h.partner N).fixed.exceptionalRank_six_iff.mp count with eight | four
  · obtain ⟨ss,nonzero,irr'⟩ := mixedSemisimple M N
    let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier N.carrier ℂ)
    let := (mixedFusion M).rigid
    obtain ⟨d,hd,norm,scale⟩ := mixed_scale M N
    have sq := (square hd irr' ss norm F B E).trans dim
    have le := H.target_rank_le_six hm _ _ (scale _) sq
    rw [← h.heckeRank_partner H N, eight, show heckeRank (candidate 2 0) = 8 from
      (rank_table 3).1] at le
    omega
  · have card : Nat.card (SimpleClass N.carrier) = 4 := by
      rw [← h.heckeRank_partner H N, four]
      exact (rank_table 1).1
    apply (H.actionRow_iff N _).mp
    have eq := (H.actionRow_rank (moduleClass N)).trans card
    revert eq
    cases H.actionRow (moduleClass N) <;> decide

include h H in
theorem exceptional_algebra (hm : H.Lifts M .r2)
    (t : MoritaDualEquivalence (C := C) (D := P) ℂ M.carrier)
    (p : HeckeCenter P) (seven : NoncommutativeSeven P)
    (five : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 3 + 6*φ →
      Nonempty (AlgebraX5.Cells i.rep)) :
    ∃ (N : SemisimpleModuleModel.{0} ℂ C) (e : Fin 7 ≃ SimpleClass P) (B : Mon P),
      H.Lifts N .r4 ∧ categoryTable ℂ e = HeckeCenter.Exceptional.based ∧ Row.r2.Realizes e ∧
      Nonempty (B.X ≅ (𝟙_ P) ⊞ (e 5).rep) ∧ Nat.card (SimpleClass (RightModules B.X)) = 6 ∧
      BimoduleRepresentative B N.partner.tensorClass := by
  obtain ⟨e,R,tb,_,mult,_⟩ := p.exceptional_rules (p.exceptional_iff.mp seven)
  have dim (j) : fusionFPDim ℂ (e j).rep = Row.r2.dim j := R.dim j
  obtain ⟨cells⟩ := five (e 5) (by
    rw [dim]; change ((3 : ℕ) : ℝ) + (6 : ℕ) * φ = _; norm_num)
  obtain ⟨B,⟨g⟩,conn,sep,_⟩ := cells.proposition8_1
  have obj (i : Fin 7) : Module.finrank ℂ ((e i).rep ⟶ B.X) = RankSix.support i := by
    have add := (homToBiconeEquiv ℂ (BinaryBiproduct.bicone (𝟙_ P) (e 5).rep)
      biprod.total (e i).rep).finrank_eq.trans (Module.finrank_prod ..)
    rw [(Linear.homCongr ℂ (Iso.refl (e i).rep) g).finrank_eq, add,
      ← (Linear.homCongr ℂ (Iso.refl (e i).rep) R.unitIso).finrank_eq,
      simpleClass_hom_finrank, simpleClass_hom_finrank]
    simp [RankSix.support]
  have six := RankSix.rank_of_algebra ℂ e R.unitIso mult B sep obj
  have fp : fusionFPDim ℂ B.X = 4 + 6*φ := by
    let := SimpleClass.fintype ℂ P
    rw [fusionFPDim_sum_simples, ← e.sum_comp]
    simp only [obj, dim, RankSix.support, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [Row.dim,Row.a,Row.b]
    ring
  obtain ⟨N,hn,a⟩ := four H h hm t B sep conn fp six
  exact ⟨N,e,B,hn,tb,R.dim,⟨g⟩,six,a⟩

end Representatives
end CatLib.MoritaClassification
