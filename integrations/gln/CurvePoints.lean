/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:40:26 +08:00
-/
import integrations.gln.FiniteTame
import integrations.gln.Rankin
import AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TopologicallyUnipotent

/-! # Trace values pulled back to a test curve

The map can have finite tame inertia at the omitted places. The same
condition will hold for the companion, allowing the Euler characteristic
formula on the open curve. The complexity is bounded in terms of
the genus and the degrees of the omitted places.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Rankin

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {p q n b m C : ℕ} [Fact p.Prime] {H : Type} [Group H]
  {S : ValuationSubringSet K}

/-- Match Frobenius after passing from a place to a rational point. -/
def Rankin.Point.Represents (x : Point ka K S n) (f : GK K →* H) (a : H) : Prop :=
  ∃ g ∈ (places ka K).frobenius x.v, IsConj (f g ^ (n / x.v.deg)) a

/-- The excess of reciprocal zeros over poles for the constant system
on the open curve is at most t. -/
def ZetaBound (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (p : ℕ) [Fact p.Prime] (S : ValuationSubringSet K) (t : ℕ) : Prop :=
  ∃ Z P : Multiset (PadicAlgCl p), 0 ∉ P ∧
    Sat.IsPartialLFunction₄ (ka := ka) (fun _ => ({1} : Multiset (PadicAlgCl p)))
      S Z P ∧ Z.card ≤ t + P.card

variable [TopologicalSpace H] {X : FrobeniusPoints H}

/-- A curve in characteristic prime to the source coefficient prime.
The finite field has q elements, independently of m. -/
structure Slice (X : FrobeniusPoints H) (p q t : ℕ) [Fact p.Prime] where
  k : Type
  K : Type
  [baseField : Field k]
  [finite : Finite k]
  [field : Field K]
  [alg : Algebra k K]
  global : B.IsFunField k K
  hp : (p : k) ≠ 0
  card : Nat.card k = q
  map : GK K →* H
  cont : Continuous map
  omitPlaces : Finset (P k K)
  nonempty : omitPlaces.Nonempty
  complexity : ∀ g : ℤ, PadicSections.B.IsGenus k K g →
    2*g - 2 + (∑ v ∈ omitPlaces, (v.deg : ℤ)) ≤ t
  images : ∀ i, 0 < i → ∀ y : Point k K (B2.sS omitPlaces) i,
    ∃ a ∈ X.points i, y.Represents map a

attribute [instance] Slice.baseField Slice.finite Slice.field Slice.alg

def Slice.Through {t : ℕ} (L : Slice X p q t) (n : ℕ) (a : H) : Prop :=
  ∃ x : Point L.k L.K (B2.sS L.omitPlaces) n, x.Represents L.map a

structure ClosedCurve (X : FrobeniusPoints H) (p q t : ℕ) [Fact p.Prime]
    extends Slice X p q t where
  onto : Function.Surjective map
  tame : FiniteTame omitPlaces map

def ClosedCurve.Through {t : ℕ} (L : ClosedCurve X p q t) (n : ℕ) (a : H) : Prop :=
  ∃ x : Point L.k L.K (B2.sS L.omitPlaces) n, x.Represents L.map a

/-- Curves with linear growth through two points of prescribed degrees.
There is no coefficient system in this condition. -/
def DegreeCurvesOver (X : FrobeniusPoints H) (p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ b : ℕ, 0 < b → ∀ w ∈ X.points b,
    ∃ C : ℕ, ∀ᶠ m : ℕ in Filter.atTop, ∀ a ∈ X.points (m+b),
      ∃ L : ClosedCurve X p q (C*m), L.Through b w ∧ L.Through (m+b) a

def DegreeCurves (X : FrobeniusPoints H) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ q : ℕ, 1 < q ∧ DegreeCurvesOver X p q

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl p} {ρ : Representation ℂ H V}

omit [TopologicalSpace H] in
theorem Rankin.Point.trace {f : GK K →* H} {x : Point ka K S n} {a : H}
    (rep : x.Represents f a) (hn : 0 < n)
    {σ : Gal K p (finrank ℂ V)} (mat : σ.ρ = adicMatrices κ (pull ρ f))
    {A : Sat ka K (PadicAlgCl p)} (root : σ.HasFrobeniusRootsAt x.v (A x.v)) :
    value κ.symm.toRingHom A x = character ρ a := by
  obtain ⟨_,⟨w,hw,g,hg,rfl⟩,h⟩ := rep
  have div : 1 ≤ n / x.v.deg := Nat.div_pos (Nat.le_of_dvd hn x.dvd)
    (Nat.pos_of_dvd_of_pos x.dvd hn)
  rw [value,← root.2 w hw g hg,TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ _ div,
    mat,← character_conj ρ h]
  change κ.symm (((matrixPlace V κ (ρ (f g⁻¹))) ^ (n / x.v.deg)).trace) = _
  rw [← map_pow,matrixPlace.trace,RingEquiv.symm_apply_apply,character,map_pow ρ]

/-- System on a slice. Only the restriction of this representation
needs to be irreducible, and only its inertia has to be finite tame. -/
theorem Slice.system (L : Slice X p q C) (c : PlaceContinuous κ.toRingHom ρ)
    (ir : (pull ρ L.map).IsIrreducible) (det : determinantFinite ρ)
    (ram : FiniteTame L.omitPlaces (adicMatrices κ (pull ρ L.map))) :
    ∃ σ : Gal L.K p (finrank ℂ V), σ.IsIrreducibleFiniteOrderDet L.k ∧
      FiniteTame L.omitPlaces σ.ρ ∧ σ.ρ = adicMatrices κ (pull ρ L.map) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GK L.K))
    (pull ρ L.map).asModule
  refine ⟨localSystem (κ := κ) (ρ := pull ρ L.map) (c.comp L.cont),
    ⟨finrank_pos,?_,adicMatrices.span κ ir,adicMatrices.det_order κ (det.pull L.map)⟩,ram,rfl⟩
  apply (L.omitPlaces.finite_toSet.image (fun v => v.1)).subset
  rintro _ ⟨v,rfl,hv⟩
  exact ⟨v,Classical.byContradiction fun e => hv
    (ram.unr (σ := localSystem (κ := κ) (ρ := pull ρ L.map) (c.comp L.cont)) v e),rfl⟩

theorem Slice.tame {U : Type} [Group U] (L : Slice X p q C) {j : H →* U}
    (t : FiniteTame L.omitPlaces (j.comp L.map)) (π : Representation ℂ U V) (κ : ℂ ≃+* PadicAlgCl p) :
    FiniteTame L.omitPlaces (adicMatrices κ (pull (pull π j) L.map)) := by
  apply t.of_inertia
  intro v g _ hg
  apply Units.ext
  change matrixPlace V κ (π ((j.comp L.map) g)) = 1
  rw [hg,map_one π,map_one]

theorem nonzero_point (dense : Dense X.forward) (cover : X.Exhaustive)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) :
    ∃ b : ℕ, 0 < b ∧ ∃ w ∈ X.points b, character ρ w ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) ρ.asModule
  by_contra! h
  have eq : (fun x => κ (character ρ x)) = fun _ => 0 := by
    refine dense.denseRange_val.equalizer (c (LinearMap.trace ℂ V)) continuous_const ?_
    funext ⟨x,hx⟩
    change κ (character ρ x) = 0
    obtain ⟨i,hi,y,hy,e⟩ := cover x hx
    rw [← character_conj ρ e,h i hi y hy,map_zero]
  have e := congrFun eq 1
  have pos : 0 < finrank ℂ V := finrank_pos
  simp [character,LinearMap.trace_one,pos.ne'] at e

end CatLib.Frobenius.Gln
