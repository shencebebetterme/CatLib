/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:20:32 +08:00
-/
import integrations.gln.StrictCurve
import integrations.gln.GaloisWeights
import CatLib.FusionCategory.Frobenius.InvariantDetection

/-! # Comparing invariants along a curve with large finite image -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory GeometricIndexFinite
open Module Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open scoped Classical

variable {A B₀ V W : Type} [Group A] [TopologicalSpace A] [Group B₀] [TopologicalSpace B₀]
  [T2Space A] [IsTopologicalGroup A]
  [CompactSpace B₀] [T2Space B₀] [IsTopologicalGroup B₀] [TotallyDisconnectedSpace B₀]
  {i : B₀ →* A} {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K] [CharP k t]

local notation "Δ" => GeometricGaloisSubgroup₇ t (⊤ : Subgroup (GK K))

/-- For this comparison the curve needs no ramification bound along the complement. -/
theorem invariant_curve (hp : p ≠ t) (hl : ℓ ≠ t) (N : NormalInclusion i)
    (global : B.IsFunField k K) (a : A) (X : Set A)
    (curves : ∀ L : OpenNormalSubgroup B₀,
      ∃ (Z : ValuationSubringSet K) (v : GK K →* A) (s : Δ →* B₀),
        Z.Finite ∧ (∃ x ∈ Z, x ≠ ⊤) ∧ Continuous v ∧
        (∀ g ∈ InertiaOff₂ Z, v g = 1) ∧ (∀ x, v x.val = i (s x)) ∧ FullMod L s ∧
        (∀ g : GK K, (∀ x ∈ kSet (K := K) t, g x = x ^ Nat.card k) →
          ∃ y, v g = i y * a) ∧
        ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → v g ∈ X)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (small : ∀ g ∈ X, ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ < 1)
    (match_at : ∀ g ∈ X, (ρ g).charpoly = (τ g).charpoly) :
    (N.invariantRoots ρ a).filter (fun z => middleRadius (Nat.card k) ≤ ‖z‖) =
    (N.invariantRoots τ a).filter (fun z => middleRadius (Nat.card k) ≤ ‖z‖) := by
  have h : IsFunctionFieldCharPrimeToEll p t k K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,global⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace Δ := geo_compact h isOpen_univ
  obtain ⟨L,x⟩ := N.invariant_mod c
  obtain ⟨M,y⟩ := N.invariant_mod d
  obtain ⟨Z,v,s,few,pt,cv,unr,comm,full,lift,tests⟩ := curves (L ⊓ M)
  have geom : InertiaOff₂ Z ⊆ (Δ).subtype.range := by
    rw [Subgroup.range_subtype]
    rintro g ⟨w,hw,m⟩
    exact ge_in h hw.1 m (Subgroup.mem_top _)
  obtain ⟨Q,T,j,u,r,F,gen,kill,onto,fac⟩ := (geo_normal t ⊤).unramified_universal
    geom (stable_off h Z) t
  obtain ⟨f,eq⟩ := fac v (isClosed_eq cv continuous_const) unr
  have cf : Continuous f :=
    (F.arith.isClosedMap.isQuotientMap F.arith onto).continuous_iff.mpr (show Continuous (f.comp r) by rw [← eq]; exact cv)
  let C : AffineCurve j t :=
    { k := k
      K := K
      global := global
      Z := Z
      few := few
      puncture := pt
      map := r
      cont := F.arith
      unr := kill
      geom := u
      continuous := F.geom
      onto := F.surj
      lift := fun g => (F.commute g).symm
      generators := gen }
  obtain ⟨b⟩ := C.frobenius hp
  have pw (z : Cl K) (m : z ∈ kSet (K := K) t) : b.lift z = z ^ Nat.card k := by
    have u := b.powers 1 z m
    rw [pow_one,Nat.mul_one,← b.size] at u
    exact u
  have m (g : Δ) : f (j (u g)) = i (s g) := by
    rw [← F.commute,← MonoidHom.comp_apply,← eq]
    exact comm g
  have e : ∃ z, f (r b.lift) = i z * a := by
    rw [← MonoidHom.comp_apply,← eq]
    exact lift _ pw
  have l : FullMod L s := fun z => (full z).imp (fun _ w => w.1)
  have n : FullMod M s := fun z => (full z).imp (fun _ w => w.2)
  rw [← x F.target f _ a s u F.surj m l e,← y F.target f _ a s u F.surj m n e]
  have Xg (w) (hw : IsPlaceOff C.Z w) (g) (hg : FrobAt g w) : f (C.map g) ∈ X := by
    change (f.comp r) g ∈ X
    rw [← eq]
    exact tests _ hw _ hg
  refine AffineCurve.strict_comparison F.target b hp hl (c.comp cf) (d.comp cf)
    (fun w hw g hg => small _ (Xg w hw g hg)) (fun w hw g hg => ?_) ?_
  · rw [← show (pull ρ f (C.map g)).charpoly = (pull τ f (C.map g)).charpoly from
      match_at _ (Xg w hw g hg)]
    exact small _ (Xg w hw g hg)
  intro w hw g hg n _
  have e' : (pull ρ f (C.map g)).charpoly = (pull τ f (C.map g)).charpoly :=
    match_at _ (Xg w hw g hg)
  unfold character
  rw [map_pow (pull ρ f),map_pow (pull τ f),power_trace_roots,power_trace_roots,e']

end CatLib.Frobenius.Gln
