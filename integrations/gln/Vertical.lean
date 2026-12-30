/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:07:21 +08:00
-/
import integrations.gln.Reducible
import integrations.gln.Density
import integrations.gln.InertiaTransfer

/-! # Lifting a system to a new place on a vertical curve

The map from this curve to the ambient space need not be surjective
on fundamental groups. Use the function field of the curve and the
description of the fundamental group as a quotient by inertia.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Module Set

variable {p ℓ : ℕ} {P : ProfiniteGrp} {U : Set P}

/-- Two presentations used on vertical curves. One may keep all
inertia at the missing places, or impose relations there which leave
inertia of bounded order. In the latter case only relations internal
to an inertia group are needed as normal generators. -/
inductive InertiaPresentation (C : TestCurve U p ℓ) : Prop where
  | openCurve (gen : (C.map.ker : Set (GK C.K)) ⊆ closure (Subgroup.normalClosure
      {g | ∃ v ∉ C.omitPlaces, g ∈ (places C.k C.K).inertia v} : Set (GK C.K)))
  | bounded (r : ℕ) (pos : 0 < r)
      (kill : ∀ v ∈ C.omitPlaces, ∀ g ∈ (places C.k C.K).inertia v, C.map (g^r) = 1)
      (gen : (C.map.ker : Set (GK C.K)) ⊆ closure (Subgroup.normalClosure
        {g | C.map g = 1 ∧ ∃ v, g ∈ (places C.k C.K).inertia v} : Set (GK C.K)))

/-- A function field presentation of the points and fundamental group. -/
structure Presentation (U : Set P) (p ℓ : ℕ) where
  field : TestCurve U p ℓ
  exhaustive : U ⊆ field.map '' field.points
  generated : InertiaPresentation (P := P) field

variable {G B V : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A.Total V}

/-- Descend a companion through the same inertia relations. -/
theorem InertiaPresentation.factor (facts : LocalFactors)
    {C : TestCurve U p ℓ} (h : InertiaPresentation (P := P) C)
    {σ : Representation ℂ P V} {τ : Representation ℂ (GK C.K) V}
    (c : PlaceContinuous κ.toRingHom σ) (t : PlaceContinuous ι.toRingHom τ)
    (pur : ∀ x ∈ U, PureAt σ x)
    (un : ∀ v ∉ C.omitPlaces, ∀ g ∈ (places C.k C.K).inertia v, τ g = 1)
    (eq : ∀ v ∉ C.omitPlaces, ∀ g ∈ (places C.k C.K).frobenius v,
      (σ (C.map g)).charpoly = (τ g).charpoly) :
    ∃ π : Representation ℂ P V, PlaceContinuous ι.toRingHom π ∧
      ∀ g, π (C.map g) = τ g := by
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  cases h with
  | openCurve gen =>
    refine Curve.factor_of_generators C.map C.cont C.onto τ t gen ?_
    rintro _ ⟨v,hv,hg⟩
    exact un v hv _ hg
  | bounded r pos kill gen =>
    let S := C.few.toFinset
    have mem (v) : v ∈ S ↔ v ∈ C.omitPlaces := C.few.mem_toFinset
    have a : OpenPure S (pull σ C.map) := by
      refine ⟨?_,fun v hv g hg => pur _ (C.images v (mt (mem _).mpr hv) g hg)⟩
      intro v hv g hg
      change σ (C.map g) = 1
      rw [C.unramified v (mt (mem _).mpr hv) g hg,map_one]
    have b : OpenPure S τ := by
      refine ⟨fun v hv => un v (mt (mem v).mpr hv),?_⟩
      intro v hv g hg z hz
      rw [← eq v (mt (mem _).mpr hv) g hg] at hz
      exact a.pure v hv g hg z hz
    have keep := facts.inertia C.global C.hp C.hl (c.comp C.cont) t a b
      (fun v hv => eq v (mt (mem v).mpr hv)) pos (by
        intro v hv g hg
        change σ (C.map (g^r)) = 1
        rw [kill v ((mem _).mp hv) g hg,map_one])
    refine Curve.factor_of_generators C.map C.cont C.onto τ t gen ?_
    rintro g ⟨hg,v,h⟩
    apply keep v g h
    change σ (C.map g) = 1
    rw [hg,map_one]

theorem Presentation.lift (lc : LC) (k0 : K0) (facts : LocalFactors)
    (h : Presentation (P := P) U p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ) {f : P →* A.Total} (cf : Continuous f)
    (u : ∀ x ∈ U, UnitsAt ι.toRingHom ρ (f x)) (pur : ∀ x ∈ U, PureAt ρ (f x)) :
    ∃ τ : Representation ℂ P V, PlaceContinuous ι.toRingHom τ ∧
      ∀ x ∈ U, character τ x = character ρ (f x) := by
  let C := h.field
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  let σ : Gal C.K p (finrank ℂ V) :=
    ⟨adicMatrices κ (pull ρ (f.comp C.map)),adicMatrices.cont (κ := κ)
      (ρ := pull ρ (f.comp C.map)) (c.comp (cf.comp C.cont)),
      A.curve_coefficients d c (f.comp C.map)⟩
  have unr (v : FunctionFieldLanglands.P C.k C.K) (hv : v ∉ C.omitPlaces) : σ.Unr v := by
    intro w hw g hg
    apply Units.ext
    change matrixPlace V κ (ρ (f (C.map g))) = 1
    rw [C.unramified v hv g ⟨w,hw,hg⟩,map_one,map_one ρ,map_one]
  have ram : (σ.Ram C.k).Finite := by
    apply (C.few.image (fun v => v.1)).subset
    rintro _ ⟨v,rfl,hv⟩
    exact ⟨v,Classical.byContradiction fun z => hv (unr v z),rfl⟩
  obtain ⟨_,v,hv,g,hg,_⟩ := C.dense.nonempty
  let e := (κ.symm.trans ι).toRingHom
  have unit : ∀ z ∈ (σ.ρ g).val.charpoly.roots, ‖e z‖ = 1 := by
    intro z hz
    change z ∈ (matrixPlace V κ (ρ (f (C.map g)))).charpoly.roots at hz
    rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map] at hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    change ‖ι (κ.symm (κ a))‖ = 1
    rw [RingEquiv.symm_apply_apply]
    exact u _ (C.images v hv g hg) a ha
  obtain ⟨M,t,w⟩ := transfer_reducible lc k0 C.global C.hp C.hl e σ ram hg unit
  obtain ⟨τ,ct,l⟩ := representation_of_matrices (V := V) ι M t
  have roots (j) (hj : j ∉ C.omitPlaces) (y) (hy : y ∈ (places C.k C.K).frobenius j) :
      (ρ (f (C.map y))).charpoly = (τ y).charpoly := by
    have eq := (w j (unr j hj)).2 y hy
    rw [← l y] at eq
    exact matrixPlace.compare_roots κ ι (ρ (f (C.map y))) (τ y) eq
  have un (j) (hj : j ∉ C.omitPlaces) (y) (hy : y ∈ (places C.k C.K).inertia j) :
      τ y = 1 := by
    apply (matrixPlace V ι).injective
    rw [l,(w j (unr j hj)).1 y hy,Units.val_one,map_one]
  have gen : InertiaPresentation (P := P) C := h.generated
  obtain ⟨π,cp,b⟩ := InertiaPresentation.factor (C := C) (P := P) (σ := pull ρ f)
    (τ := τ) (κ := κ) (ι := ι) facts gen (c.comp cf) ct (fun x hx => pur x hx) un
      (fun j hj y hy => roots j hj y hy)
  refine ⟨π,cp,fun x hx => ?_⟩
  obtain ⟨_,⟨j,hj,y,hy,m,_,rfl⟩,rfl⟩ := h.exhaustive hx
  have poly := roots j hj y hy
  change character π (C.map (y ^ m)) = character ρ (f (C.map (y ^ m)))
  rw [character,character,b,map_pow C.map,map_pow f,map_pow ρ,map_pow τ]
  exact (powers_of_charpoly poly m).symm

omit [Fact p.Prime] [Fact ℓ.Prime] in
/-- All the unramified Frobenius elements already suffice for density. -/
theorem Presentation.dense (h : Presentation (P := P) U p ℓ) : Dense U := by
  let C := h.field
  have d : Dense {g : GK C.K | C.map g⁻¹ ∈ U} :=
    dense_setOf_of_forall_frobAt C.global C.omitPlaces C.few fun v hv w hw g hg =>
      C.images v hv _ ⟨w,hw,g,hg,rfl⟩
  let inv := Homeomorph.inv (GK C.K)
  apply (C.onto.denseRange.dense_image C.cont
    (inv.surjective.denseRange.dense_image inv.continuous d)).mono
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact hg

end CatLib.Frobenius.Gln
