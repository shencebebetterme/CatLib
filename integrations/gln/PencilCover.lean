/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:31:44 +08:00
-/
import integrations.gln.PencilSurjection
import CatLib.FusionCategory.Frobenius.PencilFibres
import CatLib.FusionCategory.Frobenius.SmallPolynomialFibres
import Lean.Util.CollectAxioms

/-! # A finite covering of the tripod with unmarked zero fibre -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open Polynomial
open GaloisActionOnCovers

local instance : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed

theorem exists_cover (j : Qb →+* ℂ) (n : ℕ) : Nonempty (Cover n) := by
  let S := (algebraMap ℚ Qb) '' range (@value n)
  obtain ⟨g,d,e⟩ := belyiStep2_holds S ((finite_range _).image _) (image_subset_range _ _)
  have h (z : Qb) (p : z ∈ S ∨ aeval z (derivative g) = 0) :
      aeval z g = 0 ∨ aeval z g = 1 := e _ p
  refine ⟨postcompose j g d (fun u => ?_) (fun z he => h z (Or.inr he))⟩
  have c := h _ (Or.inl (mem_image_of_mem (algebraMap ℚ Qb) (mem_range_self u)))
  rw [aeval_algebraMap_apply,coe_aeval_eq_eval,map_eq_zero_iff _ (algebraMap ℚ Qb).injective,
    map_eq_one_iff _ (algebraMap ℚ Qb).injective] at c
  exact c

abbrev A := PuncturedLine a01

theorem inside (z : ℂ) : z ∈ range a01.val ↔ z = 0 ∨ z = 1 := by
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [a01]
  rintro (rfl|rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

variable (H : Cover n)

abbrev Y := {z : ℂ // z ∉ H.deleted ℂ}
def cover : C(Y H, A) :=
  ⟨fun z => ⟨(extPoly ℂ H.poly).eval z.val,fun e => z.property ((inside _).mp e)⟩,
    ((extPoly ℂ H.poly).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem outside_cuts (z : Y H) : z.val ∉ range (cuts n).val := by
  rintro ⟨u,e⟩
  apply z.property
  rw [← e]
  exact Or.inr (H.cuts u)

def forget : C(Y H, PuncturedLine (cuts n)) :=
  ⟨fun z => ⟨z.val,outside_cuts H z⟩,
    continuous_subtype_val.subtype_mk _⟩

def front := (moduli n).comp (forget H)

theorem finite_fibre (x : A) : ((cover H) ⁻¹' {x}).Finite := by
  refine ((H.finite ℂ x.val).preimage Subtype.val_injective.injOn).subset ?_
  intro z hz
  exact congrArg Subtype.val (show cover H z = x from hz)

def rootFamily (x : A) := extPoly ℂ H.poly - C x.val

theorem outside_deleted (w : {w : A × ℂ // (rootFamily H w.1).eval w.2 = 0}) :
    w.val.2 ∉ H.deleted ℂ := by
  have e := w.property
  simp only [rootFamily,eval_sub,eval_C,sub_eq_zero] at e
  intro h
  apply w.val.1.property
  rw [← e]
  exact (inside _).mpr h

theorem is_root (z : Y H) : (rootFamily H (cover H z)).eval z.val = 0 := by
  rw [rootFamily,eval_sub,eval_C]
  exact sub_self _

theorem root_graph (w : {w : A × ℂ // (rootFamily H w.1).eval w.2 = 0}) :
    cover H ⟨w.val.2,outside_deleted H w⟩ = w.val.1 := by
  apply Subtype.ext
  have e := w.property
  rwa [rootFamily,eval_sub,eval_C,sub_eq_zero] at e

def rootGraph (H : Cover n) : Y H ≃ₜ {w : A × ℂ // (rootFamily H w.1).eval w.2 = 0} where
  toFun z := ⟨(cover H z,z.val),is_root H z⟩
  invFun w := ⟨w.val.2,outside_deleted H w⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext (root_graph H w) rfl)
  continuous_toFun := ((cover H).continuous.prodMk continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

theorem covering : IsCoveringMap (cover H) := by
  have hc (k : ℕ) : Continuous fun x => (rootFamily H x).coeff k := by
    simp only [rootFamily,coeff_sub,coeff_C]
    split <;> fun_prop
  have hd (x : A) : (rootFamily H x).natDegree = H.poly.natDegree ∧
      (rootFamily H x).Separable := by
    have h := mt (inside _).mpr x.property
    exact ⟨H.degree ℂ x.val,H.regular _ (fun e => h (Or.inl e)) (fun e => h (Or.inr e))⟩
  exact (T.simpleRootsCovering_of_completionFacts P1.p1_all A H.poly.natDegree
    (rootFamily H) hc hd).comp_homeomorph (rootGraph H)


set_option synthInstance.maxHeartbeats 400000 in
theorem covers (n : ℕ) : Nonempty (Cover n) := by
  let i := IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)
  exact exists_cover i.toRingHom n

theorem artin : T.BraidGroupFacts := T.braidGroupFacts_of_all P1.p1_all

theorem cusp : TwistsAndCuspLoopsSingleClass :=
  T.twist_lemma_of_premises fibr.hTurnC topo.homotopy_holds fibr.completionFactA fibr.slc_holds

theorem filling : FillingStatement :=
  fillingImplication_holds (T.configurationSpace_lemma_of_freeness artin.hFrF artin.hFrP
    artin.hFrV topo.hKerCl topo.hPiHat topo.hUBas P1.p1_all.auxiliaryDatum) cusp

theorem change_origin {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [PathConnectedSpace X] (l : C(X,Z)) {x : X}
    (s : SurjOn (profinitePathMap l) (P x x) (P (l x) (l x))) (y : X) :
    SurjOn (profinitePathMap l) (P y y) (P (l y) (l y)) := by
  intro g hg
  obtain ⟨δ⟩ := PathConnectedSpace.joined x y
  have a := cls_mem δ
  have b := P.map l a
  obtain ⟨p,hp,e⟩ := s (P.mul (P.mul (P.inv b) hg) b)
  refine ⟨_,P.mul (P.mul a hp) (P.inv a),?_⟩
  rw [map_mul,map_mul,map_inv,e]
  group

theorem front_onto (z : Y H) : SurjOn (profinitePathMap (front H)) (P z z)
    (P (front H z) (front H z)) := by
  have : PathConnectedSpace (PuncturedLine (cuts n)) :=
    (fibr.completionFactA (Pair n) |>.2.2.2.2 (cuts n)).1
  intro g hg
  obtain ⟨p,hp,rfl⟩ := change_origin _ (surjective n) (forget H z) hg
  obtain ⟨q,hq,rfl⟩ := (filling (range (cuts n).val) (H.deleted ℂ) (forget H)
    (H.finite_deleted ℂ) (fun _ => rfl) z z).1 hp
  exact ⟨q,hq,profinitePathMap_comp _ _ _⟩

open Lean in
run_cmd do
  for name in [``covers, ``covering, ``front_onto] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
