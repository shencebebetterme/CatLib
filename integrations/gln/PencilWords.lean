/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:40:14 +08:00
-/
import integrations.gln.PencilTower
import integrations.gln.PencilInertia
import Lean.Util.CollectAxioms

/-! # Free profinite words at an arbitrary point of the punctured line -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory.K

def word := Hat.map (T.fw a01)
def insertPoint := profinitePathMap (inc a01)

theorem words (x y : A) : BijOn word (P x y) univ :=
  artin.hFrP _ _ x y

theorem inserts (x y : A) :
    BijOn insertPoint (P x y) (P (inc a01 x) (inc a01 y)) := by
  have h := Braids.base_facts.b.ex _ a01 x y
  have sub := ForgetfulMapSurjective.sub (Fin 2) (by simp)
  have e {x y : M (Fin 2)} {p} (hp : p ∈ P x y) : p = 1 := by
    have u : P x y ⊆ {1} := P.ind isClosed_singleton fun q =>
      (cls_congr q (Path.refl x) fun _ => Subsingleton.elim _ _).trans (cls_refl x)
    exact u hp
  exact ⟨fun p hp => P.map _ hp,h.injOn,fun p hp =>
    h.surjOn ⟨hp,e (P.map _ hp)⟩⟩

variable {x b : A} {γ δ : Path b b}

theorem write_x (st : Std b γ δ) : word (cls γ) = fx := by
  rw [word,Hat.map,cls,Hat.lift_of,MonoidHom.comp_apply,freeWord_standard_loop_zero
    artin.hFrV b γ δ st]
  rfl

theorem write_y (st : Std b γ δ) : word (cls δ) = fy := by
  rw [word,Hat.map,cls,Hat.lift_of,MonoidHom.comp_apply,freeWord_standard_loop_eq_of_one
    artin.hFrV b γ δ st]
  rfl

theorem write_ev (st : Std b γ δ) (w : F2) :
    word (ev (cls γ) (cls δ) w) = w := by
  rw [ev_map,write_x st,write_y st,ev_id]

theorem read_ev (st : Std b γ δ) (w : F2) : ev (cls γ) (cls δ) w ∈ P b b :=
  ((freenessStatement_holds artin.hFrP artin.hFrV).2 b γ δ st).mapsTo (mem_univ _)

theorem word_conj (st : Std b γ δ) {u : G A} (hu : u ∈ P b x)
    {g : G A} (hg : g ∈ P x x) {w : F2}
    (e : word g = word u * w * (word u)⁻¹) :
    g = u * ev (cls γ) (cls δ) w * u⁻¹ := by
  apply (words _ _).injOn hg (P.mul (P.mul hu (read_ev st _)) (P.inv hu))
  rw [map_mul,map_mul,map_inv,write_ev st,e]

variable {m : ProfiniteInt₃} {f : F2} {B : Fam}

theorem words_action (s : Sys m B) (tri : Tri B (act m f))
    {a : G (M (Option (Fin 2)))} (ha : a ∈ P (inc a01 x) (inc a01 x)) :
    ∃ c : F2, ∀ g ∈ P x x, ∀ g' ∈ P x x,
      insertPoint g' = a * B _ (insertPoint g) * a⁻¹ →
      word g' = c * act m f (word g) * c⁻¹ := by
  obtain ⟨⟨b,γ,δ,st⟩,_⟩ := freenessStatement_holds artin.hFrP artin.hFrV
  obtain ⟨d,hd,eq⟩ := tri b γ δ st
  obtain ⟨q,hq,one⟩ := (words b x).surjOn (mem_univ 1)
  have l := (s.bij _ _ _).mapsTo ((inserts b x).mapsTo hq)
  obtain ⟨u,hu,t⟩ := (inserts b x).surjOn (P.mul (P.mul ha l) (mem_Pi.mp hd))
  refine ⟨word u,fun g hg g' hg' e => ?_⟩
  have e' := word_conj st hq hg (w := word g) (by rw [one]; simp)
  have d' : g' = u * ev (cls γ) (cls δ) (act m f (word g)) * u⁻¹ := by
    apply (inserts x x).injOn hg' (P.mul (P.mul hu (read_ev st _)) (P.inv hu))
    rw [e,map_mul,map_mul,map_inv,t]
    conv_lhs => rw [e']
    simp only [map_mul,map_inv,insertPoint,eq]
    group
  rw [d',map_mul,map_mul,map_inv,write_ev st]

variable (H : Cover n)

def project := word.comp (profinitePathMap (cover H))

theorem project_inertia {z : Y H} {p : G (Y H)} (h : p ∈ P z z)
    (c : F2) (k : ℕ) (e : project H p = c * fx ^ k * c⁻¹) :
    profinitePathMap (front H) p = 1 := by
  obtain ⟨⟨b,γ,δ,st⟩,_⟩ := freenessStatement_holds artin.hFrP artin.hFrV
  obtain ⟨u,hu,d⟩ := (words b (cover H z)).surjOn (mem_univ c)
  refine unmarked H st h hu k ?_
  have a : cls γ ^ k ∈ P b b := mem_Pi.mp (pow_mem (mem_Pi.mpr (cls_mem γ)) k)
  apply (words _ _).injOn (P.map _ h) (P.mul (P.mul hu a) (P.inv hu))
  rw [map_mul,map_mul,map_inv,map_pow,write_x st,d]
  exact e

open Lean in
run_cmd do
  for name in [``inserts, ``words_action, ``project_inertia] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
