/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:38:48 +08:00
-/
import integrations.gln.CurvePoints
import integrations.gln.FunctionFields
import CatLib.FusionCategory.Frobenius.PointClasses
import AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius

/-! # One family of curves for both trace fields and gluing

The curve through a fixed test and each test of sufficiently high
degree already suffices. The threshold may depend on the fixed point.
Lift arbitrary conjugates of both tests along the same surjection.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Rankin Filter
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open PuncturedLineFrobeniusOrbits

variable {A : Type} [Group A] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {v : P ka K} {g h : GK K}

theorem conjugate_frobenius (a : GK K) (hg : g ∈ (places ka K).frobenius v) :
    a * g * a⁻¹ ∈ (places ka K).frobenius v := by
  obtain ⟨s,e,b,hb,rfl⟩ := hg
  refine ⟨act a s,(below_act₆ a s).trans e,_,frobAt_conj₂ a hb,?_⟩
  simp [mul_assoc]

theorem frobenius_class {u : GK K →* A} (un : (places ka K).Unramified u v)
    (hg : g ∈ (places ka K).frobenius v) (hh : h ∈ (places ka K).frobenius v) :
    IsConj (u g) (u h) := by
  obtain ⟨s,hs,b,hb,rfl⟩ := hg
  obtain ⟨t,ht,c,hc,rfl⟩ := hh
  obtain ⟨a,rfl⟩ := InfinitelyManyPlacesLemmas.conj s t (hs.trans ht.symm)
  have eq := un _ ⟨_,ht,inertAt_mul_inv_of_frobAt hc (frobAt_conj₂ a hb)⟩
  rw [map_mul,map_inv,mul_inv_eq_one] at eq
  refine isConj_iff.2 ⟨u a,?_⟩
  rw [map_inv,map_inv,← eq]
  simp [mul_assoc]

variable [TopologicalSpace A] {p q t n ℓ : ℕ} [Fact p.Prime]
  {L : PointClasses A} {a b : ℝ} {ha : 0 < a} {hb : a < b}

theorem Slice.image (C : Slice (L.tests a b ha hb) p q t)
    (un : ∀ v ∉ C.omitPlaces, (places C.k C.K).Unramified C.map v)
    (v : P C.k C.K) (hv : v ∉ C.omitPlaces)
    (g : GK C.K) (hg : g ∈ (places C.k C.K).frobenius v) :
    C.map g ∈ L.forward := by
  obtain ⟨_,_,field,_⟩ := exists_bs_and_card_eq_pow C.global C.hp
  have pos := d1 field v
  let x : Point C.k C.K (B2.sS C.omitPlaces) v.deg :=
    ⟨v,mt LocalFactorRoots.mS.mp hv,dvd_refl _⟩
  obtain ⟨z,hz,h,hh,k⟩ := C.images v.deg pos x
  change IsConj (C.map h ^ (v.deg / v.deg)) z at k
  rw [Nat.div_self pos,pow_one] at k
  exact ⟨_,pos,z,hz,k.symm.trans (frobenius_class (un _ hv) hh hg)⟩

abbrev ClosedCurve.test (C : ClosedCurve (L.tests a b ha hb) p q t) (hl : (ℓ : C.k) ≠ 0) :
    TestCurve L.forward p ℓ where
  k := C.k
  K := C.K
  global := C.global
  hp := C.hp
  hl := hl
  map := C.map
  cont := C.cont
  onto := C.onto
  omitPlaces := C.omitPlaces
  few := C.omitPlaces.finite_toSet
  unramified := C.tame.outside
  images := C.toSlice.image C.tame.outside

theorem ClosedCurve.lift (C : ClosedCurve (L.tests a b ha hb) p q t) (hl : (ℓ : C.k) ≠ 0)
    {x w : A} (hn : 0 < n) (hx : C.Through n w) (e : IsConj w x) :
    x ∈ (C.test hl).map '' (C.test hl).points := by
  obtain ⟨v,g,hg,c⟩ := hx
  obtain ⟨u,r⟩ := isConj_iff.mp (c.trans e)
  obtain ⟨s,rfl⟩ := C.onto u
  have div := Nat.div_pos (Nat.le_of_dvd hn v.dvd) (Nat.pos_of_dvd_of_pos v.dvd hn)
  have conj := conjugate_frobenius (ka := C.k) (K := C.K) (v := v.v) s hg
  refine ⟨(s * g * s⁻¹) ^ (n / v.v.deg),⟨v.v,mt LocalFactorRoots.mS.mpr v.mem,_,
    conj,n/v.v.deg,div,rfl⟩,?_⟩
  change C.map ((s * g * s⁻¹) ^ _) = x
  rw [conj_pow,map_mul,map_mul,map_inv,map_pow]
  exact r

/-- A single bound on genus and punctures for each fixed point, with
the constant field away from the two coefficient primes. -/
def Slicing (X : FrobeniusPoints A) (p ℓ : ℕ) [Fact p.Prime] : Prop :=
  ∃ q, 1 < q ∧ ¬ ℓ ∣ q ∧ DegreeCurvesOver X p q

theorem Slicing.degree {X : FrobeniusPoints A} (h : Slicing X p ℓ) : DegreeCurves X p := by
  obtain ⟨q,hq,_,curves⟩ := h
  exact ⟨q,hq,curves⟩

variable [Fact ℓ.Prime]

theorem Slice.away {X : FrobeniusPoints A} (C : Slice X p q t)
    (hq : ¬ ℓ ∣ q) : (ℓ : C.k) ≠ 0 := by
  obtain ⟨s,f,hB,e⟩ := exists_bs_and_card_eq_pow C.global C.hp
  have := hB.2.2.2.1
  intro h
  have es := (Nat.prime_dvd_prime_iff_eq hB.1 (Fact.out : ℓ.Prime)).mp
    ((CharP.cast_eq_zero_iff C.k s ℓ).mp h)
  apply hq
  rw [← C.card,e,← es]
  exact dvd_pow_self _ (Nat.ne_of_gt (r1 hB e))

/-- In positive degrees the same curves provide the links needed for
gluing. There is no assumption about a curve through two small points. -/
theorem Slicing.through [IsTopologicalGroup A] [CompactSpace A]
    (h : Slicing (L.tests a b ha hb) p ℓ) : ThroughCurves L.forward p ℓ := by
  obtain ⟨q,hq,away,curves⟩ := h
  refine ⟨L.inhabited,L.common ?_⟩
  rintro x ⟨d,hd,w,hw,c⟩
  obtain ⟨t,ev⟩ := curves d hd w hw
  obtain ⟨n,hn⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (n+d)] with u hu
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ u by omega)
  intro z hz y e
  obtain ⟨C,a,b⟩ := hn m (by omega) z hz
  have hl := C.toSlice.away away
  exact ⟨C.test hl,C.lift hl hd a c,C.lift hl (by omega) b e⟩

/-- The list contains all forward tests up to conjugacy and records
their classes over every finite extension of the ground field. -/
def Listed (X : FrobeniusPoints A) : Prop :=
  ∃ L : PointClasses A, L.tests X.middle X.high X.pos X.gap = X

omit [TopologicalSpace A] in
theorem listed_tests : Listed (L.tests a b ha hb) := ⟨L,rfl⟩

theorem Slicing.curves [IsTopologicalGroup A] [CompactSpace A] {X : FrobeniusPoints A}
    (h : Slicing X p ℓ) (l : Listed X) :
    ThroughCurves X.forward p ℓ ∧ X.Exhaustive ∧ DegreeCurves X p := by
  obtain ⟨L,e⟩ := l
  rw [← e] at h ⊢
  exact ⟨h.through,L.exhaustive,h.degree⟩

end CatLib.Frobenius.Gln
