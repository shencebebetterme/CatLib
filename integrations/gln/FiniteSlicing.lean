/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:27:35 +08:00
-/
import integrations.gln.SliceCompanions
import integrations.gln.Main

/-! # Finite-quotient tests for gluing and the trace field

One can choose the curves after specifying a finite quotient. The genus
bound and the starting degree may depend on the quotient. The map j
allows the curves to live on an open space before imposing the
relations that ensure tame inertia for the source.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module Filter
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A U V : Type} [Group A] [TopologicalSpace A] [Group U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ q t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {j : A →* U} {X : FrobeniusPoints A}
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {π : Representation ℂ U V}

def FiniteSlicing (X : FrobeniusPoints A) (p ℓ : ℕ) [Fact p.Prime] (j : A →* U) : Prop :=
  ∃ q : ℕ, 1 < q ∧ ¬ ℓ ∣ q ∧ ∀ N : OpenNormalSubgroup A,
    ∀ b : ℕ, 0 < b → ∀ w ∈ X.points b, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ a ∈ X.points (m+b),
      ∃ L : Slice X p q (C*m), L.Through b w ∧ L.Through (m+b) a ∧ L.Unramified ∧
        FullMod N L.map ∧ CurveTame L.omitPlaces (j.comp L.map)

omit [Fact ℓ.Prime] in
theorem Slicing.finite (h : Slicing X p ℓ) :
    FiniteSlicing X p ℓ (MonoidHom.id A) := by
  obtain ⟨q,le,away,z⟩ := h
  refine ⟨q,le,away,fun N b hb w hw => ?_⟩
  obtain ⟨C,hC⟩ := z b hb w hw
  refine ⟨C,hC.mono fun m a y hy => ?_⟩
  obtain ⟨L,f,g⟩ := a y hy
  refine ⟨L.toSlice,f,g,L.tame.outside,?_,L.tame.tame⟩
  intro x
  obtain ⟨z,rfl⟩ := L.onto x
  exact ⟨z,by rw [inv_mul_cancel]; exact N.one_mem⟩

namespace FiniteSlicing

variable [IsTopologicalGroup A] [CompactSpace A] (h : FiniteSlicing X p ℓ j) (l : Listed X)

include h l in
theorem common (N : OpenNormalSubgroup A) : CommonTests X.forward fun x y =>
    ∃ (q t : ℕ) (C : Slice X p q t), C.Unramified ∧ FullMod N C.map ∧
      CurveTame C.omitPlaces (j.comp C.map) ∧ (ℓ : C.k) ≠ 0 ∧
      ∃ (n m : ℕ) (w z : A), 0 < n ∧ 0 < m ∧ C.Through n w ∧ C.Through m z ∧
        IsConj w x ∧ IsConj z y := by
  obtain ⟨L,e⟩ := l
  rw [← e] at h ⊢
  obtain ⟨q,_,away,test⟩ := h
  apply L.common
  rintro x ⟨b,hb,w,hw,c⟩
  obtain ⟨r,ev⟩ := test N b hb w hw
  obtain ⟨k,u⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (k+b)] with d hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show b ≤ d by omega)
  intro z hz y f
  obtain ⟨C,a,b',un,all,tame⟩ := u m (by omega) z hz
  exact ⟨q,_,C,un,all,tame,C.away away,b,_,w,z,hb,by omega,a,b',c,f⟩

omit [Fact ℓ.Prime] [IsTopologicalGroup A] [CompactSpace A] [TopologicalSpace A] in
theorem inhabited (l : Listed X) : X.forward.Nonempty := by
  obtain ⟨L,e⟩ := l
  rw [← e]
  exact L.inhabited

omit [IsTopologicalGroup A] [CompactSpace A] [Fact ℓ.Prime] [TopologicalSpace A] in
theorem exhaustive (l : Listed X) : X.Exhaustive := by
  obtain ⟨L,e⟩ := l
  rw [← e]
  exact L.exhaustive

variable [T2Space A] [TotallyDisconnectedSpace A]

include h l in
theorem dense : Dense X.forward := by
  have : Nonempty (OpenNormalSubgroup A) := ⟨⟨⟨⊤,isOpen_univ⟩,inferInstance⟩⟩
  intro x
  obtain ⟨a,ha⟩ := inhabited l
  have w (N : OpenNormalSubgroup A) : ∃ y ∈ closure X.forward, x⁻¹*y ∈ N := by
    obtain ⟨_,_,_,C,un,all,_⟩ := (h.common l N).one a ha
    obtain ⟨z,hz⟩ := all x
    exact ⟨C.map z,(closure_mono (Set.mapsTo_iff_image_subset.mp (C.images_forward l un)))
      (image_closure_subset_closure_image C.cont ⟨z,C.dense z,rfl⟩),hz⟩
  choose y m n using w
  exact isClosed_closure.mem_of_tendsto (tendsto_mod n) (.of_forall m)

include h in
omit [Fact ℓ.Prime] in
theorem detects (c : PlaceContinuous κ.toRingHom (pull π j))
    (ir : (pull π j).IsIrreducible) : DetectingSlices X κ (pull π j) := by
  obtain ⟨N,k⟩ := irreducible_mod c ir
  obtain ⟨q,le,_,z⟩ := h
  refine ⟨q,le,fun b hb w hw => ?_⟩
  obtain ⟨C,g⟩ := z N b hb w hw
  refine ⟨C,g.mono fun m u x hx => ?_⟩
  obtain ⟨L,a,b,_,all,tame⟩ := u x hx
  exact ⟨L,a,b,k L.map all,L.tame tame π κ⟩

include h l in
theorem lifts (ι : ℂ ≃+* PadicAlgCl ℓ) (c : PlaceContinuous κ.toRingHom (pull π j))
    (ir : (pull π j).IsIrreducible) (det : determinantFinite (pull π j))
    (N : OpenNormalSubgroup A) : CommonTests X.forward fun x y =>
      ∃ C : Curve X.forward, FullMod N C.map ∧ C.ThroughClass x ∧ C.ThroughClass y ∧
        C.SimpleLift ι.toRingHom (pull π j) ∧
        ∀ a ∈ C.points, AbsolutelyPureAt (pull π j) (C.map a) ∧
          UnitsAt ι.toRingHom (pull π j) (C.map a) := by
  obtain ⟨M,k⟩ := irreducible_mod c ir
  apply (h.common l (N ⊓ M)).mono
  rintro x y ⟨q,t,C,un,all,tame,hl,n,m,w,z,hn,hm,a,b,e,f⟩
  obtain ⟨r,u⟩ := C.transfer curveTheorems.langlands l un hl ι c
    (k C.map (all.mono inf_le_right)) det (C.tame tame π κ)
  exact ⟨C.curve l un,all.mono inf_le_left,C.through l un hn a e,C.through l un hm b f,r,u⟩


include h l in
theorem values (ι : ℂ ≃+* PadicAlgCl ℓ) (c : PlaceContinuous κ.toRingHom (pull π j))
    (ir : (pull π j).IsIrreducible) (det : determinantFinite (pull π j)) :
    ∀ x ∈ X.forward, AbsolutelyPureAt (pull π j) x ∧ UnitsAt ι.toRingHom (pull π j) x := by
  intro x hx
  obtain ⟨_,C,_,⟨a,ha,eq⟩,_,_,u⟩ :=
    (h.lifts l ι c ir det ⟨⟨⊤,isOpen_univ⟩,inferInstance⟩).one x hx
  have e : ((pull π j) (C.map a)).charpoly = ((pull π j) x).charpoly := by
    apply charpoly_of_powers
    intro n
    rw [← map_pow (pull π j),← map_pow (pull π j)]
    exact character_conj (pull π j) (eq.pow n)
  unfold AbsolutelyPureAt UnitsAt
  rw [← e]
  exact u a ha

include h l in
theorem trace_field (ι : ℂ ≃+* PadicAlgCl ℓ) (c : PlaceContinuous κ.toRingHom (pull π j))
    (ir : (pull π j).IsIrreducible) (det : determinantFinite (pull π j)) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ x ∈ X.forward, character (pull π j) x ∈ E :=
  FrobeniusPoints.trace_field (exhaustive l) (fun x hx => (h.values l ι c ir det x hx).1)
    ((h.detects c ir).estimates curveTheorems (h.dense l) (exhaustive l) c ir det).determined

include h l in
theorem glue (c : PlaceContinuous κ.toRingHom (pull π j))
    (ir : (pull π j).IsIrreducible) (det : determinantFinite (pull π j))
    (near : NearIdentity ι.toRingHom X.forward (pull π j)) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
      determinantFinite τ ∧ ∀ x ∈ X.forward, ((pull π j) x).charpoly = (τ x).charpoly := by
  obtain ⟨E,_,field⟩ := h.trace_field l ι c ir det
  have data : FiniteCurveData ι.toRingHom X.forward (pull π j) := by
    refine ⟨h.dense l,near,?_,?_⟩
    · intro N
      apply (h.lifts l ι c ir det N).mono
      rintro x y ⟨C,u,a,b,t,_⟩
      exact ⟨C,u,a,b,t.lift⟩
    obtain ⟨x,hx⟩ := inhabited l
    obtain ⟨_,C,_,_,_,a,_⟩ := (h.lifts l ι c ir det ⟨⟨⊤,isOpen_univ⟩,inferInstance⟩).one x hx
    exact ⟨C,a⟩
  exact data.companion E field X.powers det

end FiniteSlicing

open Lean in
run_cmd do
  for name in [``irreducible_mod, ``traceRankBound_of_quotients, ``TraceRankBound.reconstruct,
      ``Slice.system, ``Slice.transfer, ``DetectingSlices.estimates,
      ``FiniteSlicing.common, ``FiniteSlicing.dense, ``FiniteSlicing.trace_field,
      ``FiniteSlicing.glue] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"


end CatLib.Frobenius.Gln
