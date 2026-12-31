/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:44:38 +08:00
-/
import AnabelianGeometry.GrothendieckTeichmuller.Assembly.GrothendieckTeichmuller.Main
import Lean.Util.CollectAxioms

/-! # Keeping the cyclotomic character of a Teichmüller pair

The Galois action in gln constructs the character before passing to the
system on moduli spaces. Keep it when extracting the pair. This uses the
configuration, covering and braid arguments and does not require the
converse description of the absolute Galois group.

Adapted from constantterm/gln, revision 9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/GrothendieckTeichmuller/Assembly/GrothendieckTeichmuller/Main.lean
and Statements/GaloisAction/{Assembly,Part03}.lean (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open PadicSections PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
set_option maxHeartbeats 1400000

private theorem system (b : Base) (ta : T.PathGroupTopologyFacts) :
    L2 ∧ SystemStatement := by
  have re := NonPolarizableAndCovers.riemannExistence_holds
  have c := galoisActionImplication_holds b.cv
  have c3 := galoisActionStatement6_holds ta.hCovEx ta.hNiceOf
  have fill := fillingImplication_holds b.fi b.on
  have turns := turnsConjugateImplication_holds b.on
  have v := functionAlgebraImplication2_holds b.cn b.nf pV0
  have r0 := algebraPointsImplication0_holds re
  have r1 := algebraPointsImplication1_holds re
  have r2 := algebraPointsImplication2_holds re
  have r3 := algebraPointsImplication3_holds r1
  have g1 := galoisExistsUniqueImplication_holds c pC2 c3 r2 r3 pR4
  have g2 := galoisSecondImplication_holds c g1
  have g3 := galoisThirdImplication_holds c pC2 r1 r2 r3 g1
  have g4 := galoisFourthImplication_holds c g1
  have v1 := functionAlgebraImplication1_holds pV0
  have v3 := functionAlgebraImplication3_holds r0
  have l := firstGaloisActionLemma_holds r0 v1 pV4 g2 g3 g4
  have L := secondGaloisActionLemma_holds v1 v v3 pV4 g2 g3 g4 l
  have rot := rotationImplication_holds fill galoisTopologyFact2_holds arc_holds₂
  have cusp := cuspImplication_holds l galoisTopologyFact2_holds arc_holds₂ rot limit_holds₂ pX1
  have turn := turnStatementImplication_holds v l pX1 cusp turnIsCircleImage_holds turns
  exact ⟨L,systemImplication_holds v turn⟩

/-- The pair describes the action of the field automorphism on the tripod,
via the moduli-space tower and its action on finite covers. -/
def OfTower (τ : ℂ ≃+* ℂ) (m : ProfiniteInt₃) (f : F2) : Prop :=
  ∃ t E B, Tow τ t E ∧ Sys m B ∧
    (∀ (I : Type) [Finite I] (a : M I), IsFamilyThenPath B a (t I a) (E I)) ∧
    Tri B (act m f)

/-- Configuration and inverse-limit inputs shared with the polynomial comparison. -/
theorem base_facts : BaseFacts := by
  have p2 : FreeProfiniteGroupLemmas.All := FreeProfiniteGroupLemmas.all_of P1.p1_all
  have ta : T.PathGroupTopologyFacts := T.pathGroupTopologyFacts_of_rightExactCompletion P1.p1_lex P1.p1_all.auxiliaryDatum
  have tb : T.ConfigurationFibrationFacts := T.configurationFibrationFacts_of_all P1.p1_all
  have tc : T.BraidGroupFacts := T.braidGroupFacts_of_all P1.p1_all
  have ex : FibreSequence := T.fibration_exact_of tb.hFib tb.slc_holds tb.coveringThirdLemma tb.hFibM
  have fp : FloorIsFibreProduct := T.covering_first_lemma_of_fibration tb.hFib ex tb.slc_holds tb.coveringThirdLemma
  have hon : TwistsAndCuspLoopsSingleClass := T.twist_lemma_of_premises tb.hTurnC ta.homotopy_holds tb.completionFactA tb.slc_holds
  have fi : FillingPointsSurjective := T.configurationSpace_lemma_of_freeness tc.hFrF tc.hFrP tc.hFrV ta.hKerCl ta.hPiHat ta.hUBas P1.p1_all.auxiliaryDatum
  have hfr : Fr := T.fibre_free_of tc.hFrD tc.hFrP tc.hFrV tc.hurwitzStatement hon
  have cn : ConfigurationFact := T.connected_of tb.completionFactA
  have up : Up := T.covering_fourth_lemma_of_premise tb.hFgOn
  have nf : ContinuousNormalForm := T.normal_form_of_slice tb.slc_holds
  have tp : ModuliFrameLemmas.TurnTransport := TurnRotationClass.main ta.homotopy_holds
  have fr : ModuliFrameLemmas.FrameProperties₂ := OrderedIntervalTurns.main cn tb.hTurnC tp
  have sep : ModuliFrameLemmas.SeparatedClustersFrame := H1Top.sep cn ta.homotopy_holds ta.convex_holds tb.hTurnC tp fr
  have wa : WindingAndOrder.WDa := WindingFunctorExistence.main P1.p1_all
  have wb : WindingAndOrder.WDb := WindingLiftAdditive.main P1.p1_all
  have ord : ModuliFrameLemmas.LaminarListsHaveOrders := H1Asm.ord_of LaminarSiblingOrder.main LaminarBallOrder.main
  have sb : ModuliFrameLemmas.BraidRelationsLastPoint := T.standard_braid_of tc.braidThirdLemma tc.braidSixthLemma tc.braidFactB tc.braidFactA tc.hFrB tc.hFrP ex tb.hTurnC tc.hRk tc.braidFirstLemma
    ta.hHol tc.hPos tc.braidPermutation₂ ta.hUBas ta.hPiHat tb.hMkK tc.hFrD
  have p3 : ModuliFrameLemmas.All := PureBraidAssembly.all ⟨P1.p1_all, p2, cn, nf, up, sb, fr, ForgetfulMapSurjective.main up,
    H1Asm.wd_of wa wb (WindingContinuity.main P1.p1_all nf wa wb), ord, tp, sep,
    LaminarSeparatedConfiguration.main cn tb.hTurnC tp fr sep, ArcTwist.main cn fr ord sep, LaminarIntervalHull.main⟩
  obtain ⟨ce, as, cx⟩ := PointPushingKernel.out P1.p1_all p2 p3 ex
  have b : Base := ⟨cn, nf, ex, up, fp, fi, hfr, hon,
    T.covering_profinite_of ta.hCovD ta.hPiHat ta.hUBas P1.p1_all.inj P1.p1_lex, T.covering_second_lemma_holds, ce, as, cx⟩
  obtain ⟨_,pu,lu,ge,zl,lim⟩ := inverse_limit_statements_of_base b
  exact ⟨b,P1.p1_all,p2,p3,ta,tb,pu,lu,ge,zl,lim⟩

theorem pair_of_tower (τ : ℂ ≃+* ℂ) :
    ∃ (m : ProfiniteInt₃) (f : F2), Chi τ m ∧ IsGrothendieckTeichmullerPair m f ∧
      OfTower τ m f := by
  have b := base_facts.b
  have ta := base_facts.ta
  have tb := base_facts.tb
  have tc := T.braidGroupFacts_of_all P1.p1_all
  have p2 := base_facts.p2
  have p3 := base_facts.p3
  have la : ProfiniteBraidAction.BraidActionFacts := ⟨ProfiniteBraidAction.w1_holds₂, ProfiniteBraidAction.d1, ProfiniteBraidAction.dy, ProfiniteBraidAction.d2, ProfiniteBraidAction.D3Of_holds, ProfiniteBraidAction.opP_holds, ProfiniteBraidAction.cabling_holds, ProfiniteBraidAction.UnOf_holds,
    ProfiniteBraidAction.actOf_holds, ProfiniteBraidAction.grothendieckTeichmullerLemmaImplication_holds, ProfiniteBraidAction.kerOf_holds, ProfiniteBraidAction.fr3Of_holds, ProfiniteBraidAction.hexagonOf_holds, ProfiniteBraidAction.cycOf_holds, ProfiniteBraidAction.A3Of_holds, ProfiniteBraidAction.braidActionImplication5_holds,
    ProfiniteBraidAction.fiveOf_holds⟩
  have lb : ProfiniteBraidAction.BraidRepresentationFacts := ⟨ProfiniteBraidAction.rhoOf_holds, ProfiniteBraidAction.rhoM_holds, ProfiniteBraidAction.groupExistenceImplication_holds, ProfiniteBraidAction.braidTowerFact1_holds, ProfiniteBraidAction.braidTowerFact2_holds, ProfiniteBraidAction.braidTowerFact3_holds, ProfiniteBraidAction.TA_holds, ProfiniteBraidAction.braid_tt_holds⟩
  obtain ⟨_, db, _, _⟩ := ProfiniteBraidAction.all_of la lb ProfiniteBraidAction.LvC_holds P1.p1_all p2 p3 tc.braidPermutation₂ tc.hPos tc.hEr tc.hRk tc.braidFirstLemma
    tc.braidFourthLemma tc.braidFactB tc.braidSixthLemma tb.completionFactA tb.hMkK tb.hTurnC
  obtain ⟨l,sys⟩ := system b ta
  obtain ⟨m,hm⟩ := pX1.1 τ
  obtain ⟨t,E,hE⟩ := l τ
  obtain ⟨B,hB,path⟩ := sys τ m t E hm hE
  obtain ⟨f,hf,tri⟩ := db m B hB
  exact ⟨m,f,hm,hf,t,E,B,hE,hB,path,tri⟩

theorem pair_of_automorphism (τ : ℂ ≃+* ℂ) :
    ∃ (m : ProfiniteInt₃) (f : F2), Chi τ m ∧ IsGrothendieckTeichmullerPair m f := by
  obtain ⟨m,f,c,a,_⟩ := pair_of_tower τ
  exact ⟨m,f,c,a⟩

open Lean in
run_cmd do
  let axioms ← collectAxioms ``pair_of_automorphism
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "pair_of_automorphism depends on {ax}"
  logInfo m!"{``pair_of_automorphism} uses only {axioms}"

end CatLib.Frobenius.Gln.Braids
