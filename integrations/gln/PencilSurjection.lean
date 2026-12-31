/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:25:58 +08:00
-/
import CatLib.FusionCategory.Frobenius.CollisionLocus
import AnabelianGeometry.GrothendieckTeichmuller.Assembly.GrothendieckTeichmuller.Main
import Lean.Util.CollectAxioms

/-! # A rational punctured line surjecting on the profinite pure braid group -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

theorem topo : T.PathGroupTopologyFacts :=
  T.pathGroupTopologyFacts_of_rightExactCompletion P1.p1_lex P1.p1_all.auxiliaryDatum

theorem fibr : T.ConfigurationFibrationFacts :=
  T.configurationFibrationFacts_of_all P1.p1_all

abbrev Good (n : ℕ) := {z : Points n // discr z ≠ 0}

def family (n : ℕ) : C(Good n, PlaneConfiguration (Pair n)) :=
  ⟨fun z => ⟨collision z.val,(regular z.val).mp z.property⟩,
    (continuous_pi fun u => (continuous_iff_continuousAt.mpr
      (fun z => (analytic_collision u z).continuousAt)).comp continuous_subtype_val).subtype_mk _⟩

def move (n : ℕ) : C(PuncturedLineFamily (family n), PlaneConfiguration (Fin n)) :=
  ⟨fun w => ⟨travel w.val.1.val w.val.2,(misses _ _).mp w.property⟩,
    ((continuous_travel n).comp (show Continuous fun w : PuncturedLineFamily (family n) =>
       (w.val.1.val,w.val.2) from by fun_prop)).subtype_mk _⟩

def outside (n : ℕ) : C(Good n, PuncturedLineFamily (family n)) :=
  ⟨fun z => ⟨(z,far z.val),far_outside z.val⟩,
    (continuous_id.prodMk ((continuous_far n).comp continuous_subtype_val)).subtype_mk _⟩

def pivot (n : ℕ) : Good n := ⟨start n,(regular _).mpr (distinct n)⟩
abbrev cuts (n : ℕ) : PlaneConfiguration (Pair n) := family n (pivot n)
def zero (n : ℕ) : PuncturedLine (cuts n) := ⟨0,start_outside n⟩
def along (n : ℕ) := PuncturedLineFamily.fib (family n) (pivot n)
def line (n : ℕ) := (move n).comp (along n)
def moduli (n : ℕ) := mk.comp (line n)

theorem section_killed {x : Good n} {p : G (Good n)} (h : p ∈ P x x) :
    profinitePathMap (move n) (profinitePathMap (outside n) p) = 1 := by
  let j : C(Good n, Points n) := ⟨Subtype.val,continuous_subtype_val⟩
  let s : C(Points n, PlaneConfiguration (Fin n)) :=
    ⟨fun z => ⟨travel z (far z),(misses _ _).mp (far_outside z)⟩,
      ((continuous_travel n).comp (continuous_id.prodMk (continuous_far n))).subtype_mk _⟩
  have e : (move n).comp (outside n) = s.comp j := rfl
  have k : P (j x) (j x) ⊆ {1} :=
    P.ind isClosed_singleton fun q =>
      (cls_hom (SimplyConnectedSpace.paths_homotopic q (Path.refl _))).trans (cls_refl _)
  have eq : profinitePathMap j p = 1 := k (P.map _ h)
  rw [← profinitePathMap_comp,e,profinitePathMap_comp,eq,map_one]

theorem open_points (n : ℕ) : IsOpen {z : Points n | Injective z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have e : ∀ᶠ w in 𝓝 z, ∀ i j : Fin n, ∀ _ : i ≠ j, w i ≠ w j := by
    simp only [eventually_all]
    intro i j ij
    exact ((continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt
      |>.eventually_ne (sub_ne_zero.mpr ((show Injective z from hz).ne ij))).mono
        fun _ h => sub_ne_zero.mp h
  exact e.mono fun w hw i j eq => by_contra fun h => hw i j h eq

theorem travel_zero (z : Points n) : travel z 0 = z := by
  funext i
  simp [travel]

abbrev General (n : ℕ) := {a : PlaneConfiguration (Fin n) | discr a.val ≠ 0}

def atZero (n : ℕ) : C(General n, PuncturedLineFamily (family n)) :=
  ⟨fun z => ⟨(⟨z.val.val,z.property⟩,0),(misses _ _).mpr (by
      simpa only [travel_zero] using z.val.property)⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      |>.prodMk continuous_const).subtype_mk _⟩

theorem onto_move (n : ℕ) :
    SurjOn (profinitePathMap (move n)) (P (along n (zero n)) (along n (zero n)))
      (P (line n (zero n)) (line n (zero n))) := by
  let a : General n := ⟨⟨start n,by
    simpa only [travel_zero] using (misses _ _).mp (start_outside n)⟩,(pivot n).property⟩
  obtain ⟨sc,d⟩ := topo.hThin _ _ (open_points n)
  have dense := d discr (fun z _ => analytic_discr z) (fun z _ => discr_dense z)
  have e : (move n).comp (atZero n) = T.sv (General n) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    funext i
    change travel z.val.val 0 i = _
    simp [travel,T.sv]
  have ea : (T.sv (General n)) a = line n (zero n) :=
    (DFunLike.congr_fun e a).symm
  intro g hg
  rw [← ea] at hg
  obtain ⟨p,hp,rfl⟩ := (topo.hFillOn _ _ (topo.hNiceOf _ sc).1 dense a a).2 hg
  exact ⟨_, P.map (atZero n) hp, by rw [← profinitePathMap_comp,e]; rfl⟩


theorem generates (n : ℕ) :
    SurjOn (profinitePathMap (line n)) (P (zero n) (zero n))
      (P (line n (zero n)) (line n (zero n))) := by
  intro g hg
  obtain ⟨p,hp,rfl⟩ := onto_move n hg
  let u : PuncturedLine (cuts n) := ⟨far (start n),far_outside _⟩
  have : PathConnectedSpace (PuncturedLine (cuts n)) :=
    (fibr.completionFactA (Pair n) |>.2.2.2.2 (cuts n)).1
  obtain ⟨q⟩ := PathConnectedSpace.joined (zero n) u
  let a := cls q
  let b := profinitePathMap (along n) a
  have hb : b ∈ P (along n (zero n)) (outside n (pivot n)) := P.map (along n) (cls_mem q)
  have h := P.mul (P.mul hb hp) (P.inv hb)
  obtain ⟨l,hl,e⟩ := X.baseSectionImplication_holds fibr.hFib _ _ (family n) (outside n)
    (fun _ => rfl) (pivot n) u rfl _ h
  have z := section_killed (P.map (PuncturedLineFamily.pr (family n)) h)
  change b * p * b⁻¹ = profinitePathMap (along n) l * _ at e
  refine ⟨a⁻¹ * l * a,P.mul (P.mul (P.inv (cls_mem q)) hl) (cls_mem q),?_⟩
  rw [line,profinitePathMap_comp,map_mul (profinitePathMap (along n)),
    map_mul (profinitePathMap (along n)),map_inv (profinitePathMap (along n))]
  have eh := congrArg (profinitePathMap (move n)) e
  rw [map_mul (profinitePathMap (move n)) (profinitePathMap (along n) l),z,mul_one] at eh
  change profinitePathMap (move n) (b⁻¹ * _ * b) = _
  simp only [map_mul,map_inv,← eh]
  group

theorem surjective (n : ℕ) :
    SurjOn (profinitePathMap (moduli n)) (P (zero n) (zero n))
      (P (moduli n (zero n)) (moduli n (zero n))) := by
  intro g hg
  let z := line n (zero n)
  obtain ⟨p,hp,rfl⟩ := (fibr.hMkK _ z z (Path.refl z) (Path.refl z)).2.1 hg
  obtain ⟨q,hq,rfl⟩ := generates n hp
  exact ⟨_,hq,profinitePathMap_comp mk (line n) q⟩

open Lean in
run_cmd do
  for name in [``generates, ``surjective] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
