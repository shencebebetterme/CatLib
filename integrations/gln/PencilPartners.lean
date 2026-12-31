/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:36:18 +08:00
-/
import integrations.gln.PencilCover
import integrations.gln.TeichmullerPairs
import Lean.Util.CollectAxioms

/-! # Polynomial maps compatible with a prescribed braid action

Retain the intermediate polynomial equivariance theorem. Adapted from
AnabelianGeometry/GrothendieckTeichmuller/Assembly/GrothendieckTeichmuller/Main.lean
of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open Polynomial

theorem comparison : TeichmullerClauseC ∧ TeichmullerClauseB := by
  have l := Braids.base_facts
  have b := l.b
  have p3 := l.p3
  have tc := artin
  obtain ⟨k, qd, _⟩ := EquivariantTuples.all_of l EquivariantTuples.fundamentalGroupAction_ninth_holds EquivariantTuples.fundamentalGroupAction_sixth_holds EquivariantTuples.fundamentalGroupAction_fifth_holds EquivariantTuples.fundamentalGroupAction_tenth_holds EquivariantTuples.fundamentalGroupAction_fourth_holds EquivariantTuples.fundamentalGroupAction_first_holds EquivariantTuples.fundamentalGroupAction_third_holds EquivariantTuples.fundamentalGroupAction_eleventh_holds
    EquivariantTuples.fundamentalGroupAction_seventh_holds EquivariantTuples.fundamentalGroupAction_eighth_holds EquivariantTuples.fundamentalGroupAction_second_holds EquivariantTuples.equivarianceConclusion_holds EquivariantTuples.galoisActionAuxStatement_holds
  obtain ⟨zo, _⟩ := ProfiniteEndomorphisms.all_of b k ProfiniteEndomorphisms.ZC_holds ProfiniteEndomorphisms.restrictionAlongFieldMap_holds ProfiniteEndomorphisms.zornGaugeExtension_holds ProfiniteEndomorphisms.firstEndomorphismFact_holds ProfiniteEndomorphisms.secondEndomorphismFact_holds ProfiniteEndomorphisms.b3_holds
    ProfiniteEndomorphisms.f1_holds ProfiniteEndomorphisms.f2_holds ProfiniteEndomorphisms.endomorphismParameterChoice_holds
  have st : InductionStep₂ := step_final l
  have rk : R.ForgetTransportLiftCompatibility := R.rk_of l
  have k0 : R.K0 := R.K0_of_Lib l
  have k1 : R.K1 := R.k1_of_lib_k0 l k0
  have k2 : R.K2 := R.monodromyKerImage_k2 l
  have k4 : R.K4 := R.k4_of_lib_k0_k2_co l k0 k2 (R.CO_of_Lib l)
  have re : R.UniformizationStatementA := R.re_of l tc (R.forgetOuterInjectiveOnFixed_of_moduliFrame p3) (R.gaugeActsByMatrix_of_baseFacts l) k0 (R.J0_of_Lib l) k4 (R.B0_of_Lib l)
  have rt : R.UniformizationStatementB := R.uniformizationStatementB_of_lemmas l tc (TowerInjectivity.inj_of b p3) rk (R.forgetOuterInjectiveOnFixed_of_moduliFrame p3) k0 (R.J0_of_Lib l) k1 k2 k4
    (R.C1_of_K0_K1_K2_RK l k0 k1 k2 rk) (R.C2_of_K0_K1_K2_RK l k0 k1 k2 rk) (R.CO_of_Lib l) (R.DF_of_Lib l) (R.finiteIndexRelationClosure_of_lib l) (R.zd_of_lib l) (R.B0_of_Lib l)
  have rat : TeichmullerRationalClause := R.rat_closed l R.ra R.rb R.rc R.ro re rk R.rw (R.aux_statement_of_prior_facts l) rt
  exact ⟨zo rat st,qd⟩

local instance : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed

set_option synthInstance.maxHeartbeats 400000 in
theorem extend {m : ProfiniteInt₃} {B : Fam} (h : Sys m B) :
    ∃ (ι σ : Qb →+* ℂ) (E : Fam), Pre ι σ E B ∧ ∀ d, Q ι σ E d := by
  have j : Nonempty (Qb →+* ℂ) := by
    exact ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom⟩
  obtain ⟨ι⟩ := j
  obtain ⟨τ,E,a⟩ := comparison.1 m B h ι
  refine ⟨ι,tw ι τ,E,a.1,fun d => comparison.2 m B h _ _ _ _ d a ?_⟩
  intro p hp _
  exact natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible Qb hp)

variable (H : Cover n) (ι σ : Qb →+* ℂ)

abbrev labelled := cf ι (H.marksIn Qb)

theorem marked : range (labelled H ι).val = H.deleted ℂ := H.image ι

def fromLine : C(PuncturedLine (labelled H ι),Y H) :=
  GaloisActionOnCovers.ComplementInclusion (marked H ι).symm.subset

def toLine : C(Y H,PuncturedLine (labelled H ι)) :=
  GaloisActionOnCovers.ComplementInclusion (marked H ι).subset

theorem retract (p : G (Y H)) :
    profinitePathMap (fromLine H ι) (profinitePathMap (toLine H ι) p) = p := by
  rw [← profinitePathMap_comp,show (fromLine H ι).comp (toLine H ι) =
    ContinuousMap.id (Y H) from rfl,gmap_id_apply]

variable {ι σ H} {B E : Fam} {z : Y H} {r : ℚ}

def RationalMap {J : Type} (L : C(Y H,M J)) : Prop :=
  ∃ u : J → ℚ[X], Rep L (fun z i => (extPoly ℂ (u i)).eval z.val)

def Along (E : Fam) (p p' : G (Y H)) : Prop :=
  ∀ (J : Type) [Finite J] (L : C(Y H,M J)), RationalMap L →
    E J (profinitePathMap L p) = profinitePathMap L p'

theorem eval_line (ι : Qb →+* ℂ) (q : ℚ[X]) (z : ℂ) :
    (extPoly Qb q).eval₂ ι z = (extPoly ℂ q).eval z := by
  rw [← rat_map ι,eval_map]

theorem at_rat (ι : Qb →+* ℂ) (e : z.val = (r : ℂ)) :
    (toLine H ι z).val = ι (r : Qb) := e.trans (map_ratCast ι r).symm

theorem compatible (qr : ∀ d, Q ι σ E d) (e : z.val = (r : ℂ))
    {p p' : G (Y H)} (hp : p ∈ P z z) (hp' : p' ∈ P z z)
    (a : E _ (profinitePathMap (inc (labelled H ι)) (profinitePathMap (toLine H ι) p)) =
        profinitePathMap (inc (labelled H σ)) (profinitePathMap (toLine H σ) p')) :
    Along E p p' := by
  intro J F L h
  obtain ⟨u,hu⟩ := h
  let v : J → Qb[X] := fun i => extPoly Qb (u i)
  let _ := Fintype.ofFinite J
  have rep (j : Qb →+* ℂ) :
      Rep (L.comp (fromLine H j)) (fun z i => (v i).eval₂ j z.val) := by
    intro x
    obtain ⟨y,k,l⟩ := hu (fromLine H j x)
    exact ⟨y,k.trans (funext fun i => (eval_line j (u i) x.val).symm),l⟩
  have aa := qr _ _ J (H.marksIn Qb) v
    (fun i => Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ i)) _ _
    (rep ι) (rep σ) r r _ _ _ _ (at_rat ι e) (at_rat ι e) (at_rat σ e) (at_rat σ e)
    _ (P.map _ hp) _ (P.map _ hp') a
  rwa [profinitePathMap_comp,profinitePathMap_comp,retract,retract] at aa

theorem partners (pre : Pre ι σ E B) (qr : ∀ d, Q ι σ E d) (e : z.val = (r : ℂ)) :
    (∀ p ∈ P z z, ∃ p' ∈ P z z, Along E p p') ∧
    ∀ p' ∈ P z z, ∃ p ∈ P z z, Along E p p' := by
  have pair : AreTwoPlacesOfElement ι σ (toLine H ι z) (toLine H σ z) :=
    ⟨r,at_rat ι e,at_rat σ e⟩
  have ex := EquivariantTuples.fundamentalGroupAction_sixth_holds Braids.base_facts.b
    B Qb ι σ E pre _ (H.marksIn Qb) _ _ _ _ pair pair
  have both (j : Qb →+* ℂ) (q : G (PuncturedLine (labelled H j))) :
      profinitePathMap (toLine H j) (profinitePathMap (fromLine H j) q) = q := by
    rw [← profinitePathMap_comp,show (toLine H j).comp (fromLine H j) =
      ContinuousMap.id _ from rfl,gmap_id_apply]
  constructor
  · intro p hp
    obtain ⟨q,hq,b⟩ := (ex.1 _ (P.map _ hp)).exists
    refine ⟨_,P.map (fromLine H σ) hq,compatible qr e hp (P.map (fromLine H σ) hq) ?_⟩
    rw [both]
    exact b
  intro p' hp'
  obtain ⟨q,hq,b⟩ := ex.2 _ (P.map _ hp')
  refine ⟨_,P.map (fromLine H ι) hq,compatible qr e (P.map (fromLine H ι) hq) hp' ?_⟩
  rw [both]
  exact b


theorem rational_cl (pre : Pre ι σ E B) {J : Type} [Finite J] {L : C(Y H,M J)}
    (l : RationalMap L) (e : z.val = (r : ℂ)) :
    ∃ c ∈ P (L z) (L z), ∀ g ∈ P (L z) (L z), E J g = c * B J g * c⁻¹ := by
  obtain ⟨u,d⟩ := l
  obtain ⟨a,t,lz⟩ := d z
  have eq (i : J) : a.val i = ((u i).eval r : ℚ) := by
    rw [t]
    dsimp only
    rw [e,extPoly,eval_map]
    change eval₂ _ (algebraMap ℚ ℂ r) _ = _
    rw [eval₂_at_apply]
    rfl
  let b : J ↪ Qb := ⟨fun i => ((u i).eval r : ℚ),fun i j h => a.property (by
    rw [eq,eq]
    exact congrArg (Rat.cast : ℚ → ℂ) (Rat.cast_injective (α := Qb) h))⟩
  have pe (j : Qb →+* ℂ) : pt j b = L z := by
    rw [lz]
    apply congrArg mk
    exact Subtype.ext (funext fun i => (map_ratCast j ((u i).eval r)).trans (eq i).symm)
  have cl := pre.cl J b
  rw [pe,pe] at cl
  obtain ⟨c,hc,h⟩ := cl
  exact ⟨_,hc,fun g hg => h _ (mem_Pi.mpr hg)⟩

def tripod (H : Cover n) := (inc a01).comp (cover H)

theorem rational_tripod (H : Cover n) : RationalMap (tripod H) := by
  refine ⟨fun o => o.elim H.poly (fun i => if i = 0 then 0 else 1),fun x =>
    ⟨lineToConf a01 (cover H x),?_,rfl⟩⟩
  funext o
  cases o with
  | none => rfl
  | some i =>
    fin_cases i <;> simp [lineToConf,a01,extPoly]

theorem rational_front (H : Cover n) : RationalMap (front H) := by
  refine ⟨fun i => C ((2^i.val)^2) + C (2^i.val) * X,fun x =>
    ⟨line n (forget H x),?_,rfl⟩⟩
  funext i
  change travel (start n) x.val i = _
  simp [travel,start,speed,extPoly]

theorem simultaneous {m : ProfiniteInt₃} (s : Sys m B) (e : z.val = (r : ℂ)) :
    ∃ a ∈ P (tripod H z) (tripod H z), ∃ b ∈ P (front H z) (front H z),
      ∀ p ∈ P z z, ∃ p' ∈ P z z,
        profinitePathMap (tripod H) p' = a * B _ (profinitePathMap (tripod H) p) * a⁻¹ ∧
        profinitePathMap (front H) p' = b * B _ (profinitePathMap (front H) p) * b⁻¹ := by
  obtain ⟨ι,σ,E,pre,qr⟩ := extend s
  obtain ⟨a,ha,ka⟩ := rational_cl pre (rational_tripod H) e
  obtain ⟨b,hb,kb⟩ := rational_cl pre (rational_front H) e
  refine ⟨a,ha,b,hb,fun p hp => ?_⟩
  obtain ⟨p',hp',a⟩ := (partners pre qr e).1 p hp
  exact ⟨p',hp', (a _ _ (rational_tripod H)).symm.trans (ka _ (P.map _ hp)),
    (a _ _ (rational_front H)).symm.trans (kb _ (P.map _ hp))⟩

open Lean in
run_cmd do
  for name in [``comparison, ``partners, ``simultaneous] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
