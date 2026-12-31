/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:42:07 +08:00
-/
import integrations.gln.PencilWords
import CatLib.FusionCategory.Frobenius.PuncturedQuotient
import Lean.Util.CollectAxioms

/-! # A single finite cover for all Grothendieck–Teichmüller actions -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

variable {H : Cover n} (z : Y H)

abbrev Loops (z : Y H) := ProfiniteFundamentalGroup z

def subgroup (z : Y H) : Loops z →ₜ* F2 :=
  (project H).comp ⟨(Loops z).subtype,continuous_subtype_val⟩

theorem injective : Injective (subgroup z) := by
  intro p p' e
  have eq := (words _ _).injOn (P.map (cover H) (mem_Pi.mp p.property))
    (P.map (cover H) (mem_Pi.mp p'.property)) e
  have u := T.covering_of_all P1.p1_all _ _ (cover H) (covering H) (finite_fibre H)
    z _ _ (P.map (cover H) (mem_Pi.mp p'.property))
  have i : (z,p.val) = (z,p'.val) :=
    u.unique ⟨rfl,mem_Pi.mp p.property,eq⟩ ⟨rfl,mem_Pi.mp p'.property,rfl⟩
  exact Subtype.ext (congrArg Prod.snd i)

theorem lifts (g : F2) :
    ∃ y : ((cover H) ⁻¹' {cover H z}), ∃ p ∈ P z y.val, project H p = g := by
  obtain ⟨w,hw,rfl⟩ := (words (cover H z) (cover H z)).surjOn (mem_univ g)
  obtain ⟨⟨y,p⟩,hy,hp,e⟩ := (T.covering_of_all P1.p1_all _ _ (cover H)
    (covering H) (finite_fibre H) z _ w hw).exists
  exact ⟨⟨_,hy⟩,p,hp,congrArg word e⟩

theorem finite_index : (subgroup z).toMonoidHom.range.FiniteIndex := by
  choose y p hp ep using lifts z
  have : Finite ((cover H) ⁻¹' {cover H z}) := (finite_fibre H _).to_subtype
  apply Chart.finite_index (subgroup z) y
  intro g h e
  have hp' := hp g
  rw [e] at hp'
  refine ⟨⟨_,mem_Pi.mpr (P.mul (P.inv hp') (hp h))⟩,?_⟩
  change project H ((p g)⁻¹ * p h) = _
  rw [map_mul,map_inv,ep,ep]

abbrev Pure (n : ℕ) := AuxiliaryBraidTypeOfRank n

variable {D : Cover (n+1)} {ρ : AuxiliaryTeichmullerType}
  {s : Operator} {m : ProfiniteInt₃} {f : F2}

theorem Spec.stable (a : Spec m f s) {p : ProfiniteBraidModFullTwist n} (h : p ∈ Pure n) :
    s n p ∈ Pure n := by
  have b := mul_mem (apply_mul_inv_mem_PQ m f n _ (a.generator n) p) h
  rwa [inv_mul_cancel_right] at b

def Spec.pure (a : Spec m f s) (n : ℕ) : Pure n →ₜ* Pure n :=
  ⟨((s n).toMonoidHom.comp (Pure n).subtype).codRestrict _ (fun p => a.stable p.property),
    ((s n).continuous.comp continuous_subtype_val).subtype_mk _⟩

def image (r : ArtinModuliData ρ) (y : Y D) : Loops y →ₜ* Pure n :=
  ⟨((back D ρ).toMonoidHom.comp (Loops y).subtype).codRestrict _ (fun p =>
    back_mem r (mem_Pi.mp p.property)),
    ((back D ρ).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem onto (r : ArtinModuliData ρ) (y : Y D) : Surjective (image r y) := by
  intro p
  obtain ⟨q,hq,e⟩ := back_onto r y p.property
  exact ⟨⟨q,mem_Pi.mpr hq⟩,Subtype.ext e⟩

theorem unramified (r : ArtinModuliData ρ) (y : Y D)
    (g : Loops y) (c : F2) (k : ℕ) (h : subgroup y g = c * fx ^ k * c⁻¹) :
    image r y g = 1 := by
  apply Subtype.ext
  change ρ n (profinitePathMap (front D) g.val) = 1
  rw [project_inertia D (mem_Pi.mp g.property) c k h,map_one]

theorem comparison_at (r : ArtinModuliData ρ) {y : Y D} {t : ℚ} (e : y.val = (t : ℂ))
    (a : Spec m f s) (h : IsGrothendieckTeichmullerPair m f) :
    ∃ u : F2, ∃ v : Pure n, ∀ p : Loops y, ∃ p' : Loops y,
      subgroup y p' = u * act m f (subgroup y p) * u⁻¹ ∧
      image r y p' = v * a.pure n (image r y p) * v⁻¹ := by
  obtain ⟨B,hB,l,tri⟩ := a.link h r
  obtain ⟨c,hc,d,hd,w⟩ := simultaneous hB e
  obtain ⟨u,eu⟩ := words_action hB tri (x := cover D y) hc
  obtain ⟨v,hv,ev⟩ := back_action r l (z := y) hd
  refine ⟨u,⟨v,hv⟩,fun p => ?_⟩
  have hp := mem_Pi.mp p.property
  obtain ⟨p',hp',q,z⟩ := w p.val hp
  refine ⟨⟨_,mem_Pi.mpr hp'⟩,eu _ (P.map (cover D) hp) _ (P.map (cover D) hp') ?_,
    Subtype.ext (ev _ hp _ z)⟩
  rwa [tripod,profinitePathMap_comp,profinitePathMap_comp] at q

/-- The subgroup, quotient and lifted cusp depend only on the number of strands.
The two changes of base point may depend on the automorphism. -/
theorem chart (n : ℕ) : ∃ L : Chart fx (Pure n),
    ∀ {m f s}, IsGrothendieckTeichmullerPair m f → ∀ a : Spec m f s,
      L.Compatible (act m f).toMonoidHom (a.pure n).toMonoidHom := by
  obtain ⟨D⟩ := covers (n+1)
  obtain ⟨t,ht⟩ := D.basepoint
  let y : Y D := ⟨t,ht⟩
  obtain ⟨ρ,r⟩ := artin_exists
  have : CompactSpace (Loops y) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  obtain ⟨L,l⟩ := Chart.of_cover (subgroup y) (image r y) (injective y) (onto r y)
    (finite_index y) (unramified r y)
  refine ⟨L,?_⟩
  intro m f s h a
  obtain ⟨u,v,k⟩ := comparison_at r (y := y) (t := t) rfl a h
  exact l _ _ u v k

open Lean in
run_cmd do
  for name in [``finite_index, ``comparison_at, ``chart] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
