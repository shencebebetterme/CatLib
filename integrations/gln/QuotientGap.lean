/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:22:11 +08:00
-/
import integrations.gln.MarkedWeights

/-! # Passing the curve estimate through arbitrary arithmetic quotients -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Weights
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open GeometricIndexFinite

variable {A D V k K : Type} [Group A] [TopologicalSpace A] [Group D] [TopologicalSpace D]
  [Field k] [Finite k] [Field K] [Algebra k K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  [CharP k p] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
  {f : GK K →* A} {i : D →* A} {Z : ValuationSubringSet K}

local notation "Δ" => GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))

variable [CompactSpace D] [T2Space A] [IsTopologicalGroup A]

theorem curve_gap (global : B.IsFunField k K) (hp : ℓ ≠ p)
    (few : Z.Finite) (cut : ∃ v ∈ Z, v ≠ ⊤)
    (cf : Continuous f) (off : ∀ g ∈ InertiaOff₂ Z, f g = 1)
    (N : NormalInclusion i) (geom : (f.comp (Δ).subtype).range = i.range) :
    ∃ t ∈ marked k f, Vanish N κ.toRingHom t := by
  have h : IsFunctionFieldCharPrimeToEll ℓ p k K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,global⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace Δ := geo_compact h isOpen_univ
  have sub : InertiaOff₂ Z ⊆ (Δ).subtype.range := by
    rw [Subgroup.range_subtype]
    rintro g ⟨w,hw,m⟩
    exact ge_in h hw.1 m (Subgroup.mem_top _)
  obtain ⟨Q,T,j,u,r,F,gen,kill,onto,fac⟩ := (geo_normal p ⊤).unramified_universal
    sub (stable_off h Z) p
  obtain ⟨v,eq⟩ := fac f (isClosed_eq cf continuous_const) off
  have cv : Continuous v :=
    (F.arith.isClosedMap.isQuotientMap F.arith onto).continuous_iff.mpr
      (show Continuous (v.comp r) by rw [← eq]; exact cf)
  have im : (v.comp j).range = i.range := by
    have e : (v.comp j).comp u = f.comp (Δ).subtype := by
      ext g
      exact (congrArg v (F.commute g).symm).trans (DFunLike.congr_fun eq.symm g.val)
    rw [← geom,← e]
    exact SetLike.coe_injective (F.surj.range_comp (v.comp j)).symm
  let m : Q →* i.range := (v.comp j).codRestrict i.range
    (fun g => by rw [← im]; exact ⟨g,rfl⟩)
  let s := (MonoidHom.ofInjective N.injective).symm.toMonoidHom.comp m
  have w (g) : v (j g) = i (s g) :=
    (congrArg Subtype.val ((MonoidHom.ofInjective N.injective).apply_symm_apply (m g))).symm
  have ss : Function.Surjective s := by
    intro g
    obtain ⟨x,hx⟩ := show i g ∈ (v.comp j).range from by rw [im]; exact ⟨g,rfl⟩
    exact ⟨x,N.injective ((w x).symm.trans hx)⟩
  have cs : Continuous s := by
    rw [(N.continuous.isClosedEmbedding N.injective).isInducing.continuous_iff]
    exact show Continuous (fun x => i (s x)) by
      simp_rw [← w]
      exact cv.comp F.target.continuous
  have square : FrobeniusMap j i s v := ⟨F.target,N,cs,cv,ss,w⟩
  let C : AffineCurve j p :=
    { k := k, K := K, global := global, Z := Z, few := few, puncture := cut
      map := r, cont := F.arith, unr := kill
      geom := u, continuous := F.geom, onto := F.surj
      lift := fun g => (F.commute g).symm, generators := gen }
  let S := (few.preimage (f := fun x : P k K => x.val) Subtype.val_injective.injOn).toFinset
  have dense : Dense {g : GK K | ∃ x : P k K, x ∉ S ∧
      ∃ z : ClosureValuationSubring K, below z = x.val ∧ FrobAt g z} :=
    dense_setOf_of_forall_frobAt global S S.finite_toSet
      fun x hx z e g hg => ⟨x,hx,z,e,hg⟩
  obtain ⟨g,x,hx,z,e,hg⟩ := dense.nonempty
  have a : C.Good (r g) := ⟨x,hx,z,e,g,hg,rfl⟩
  have ev : x ∈ S ↔ x.val ∈ Z := Set.Finite.mem_toFinset _
  refine ⟨f g,⟨x,z,g,e,hg,IsConj.refl _,1,one_pos,?_⟩,?_⟩
  · intro y hy
    rw [pow_one]
    exact unramified_at f off (v := x) (mt ev.mpr hx) y hy
  rw [eq]
  exact Vanish.quotient square (C.vanishing F.target hp a)

end CatLib.Frobenius.Gln
