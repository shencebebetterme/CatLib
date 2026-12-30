/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:33:07 +08:00
-/
import integrations.gln.FiniteSlicing
import integrations.gln.CurveTower

/-! # Descent from the open space to a quotient by inertia

Each relation can be checked on its own punctured curve. Neither
surjectivity on that curve nor agreement of the characteristic
polynomials at the punctures is required.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module Set
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {H U V : Type} [Group H] [TopologicalSpace H] [Group U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ q t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {j : H →* U} {D : Set H}
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {π : Representation ℂ U V} {τ : Representation ℂ H V}

/-- A curve on which to check a relation. The ramification bound is
only imposed in the quotient. -/
structure PuncturedTest (j : H →* U) (D : Set H) (p ℓ : ℕ) where
  k : Type
  K : Type
  [baseField : Field k]
  [finite : Finite k]
  [field : Field K]
  [alg : Algebra k K]
  global : B.IsFunField k K
  hp : (p : k) ≠ 0
  hl : (ℓ : k) ≠ 0
  map : GK K →* H
  cont : Continuous map
  cut : Finset (P k K)
  outside : ∀ v ∉ cut, (places k K).Unramified map v
  images : ∀ v ∉ cut, ∀ g ∈ (places k K).frobenius v, map g ∈ D
  orders : ∃ r : ℕ, 0 < r ∧ ∀ v ∈ cut, ∀ g ∈ (places k K).inertia v, j (map (g^r)) = 1

attribute [instance] PuncturedTest.baseField PuncturedTest.finite PuncturedTest.field
  PuncturedTest.alg

omit [Fact ℓ.Prime] in
def Slice.punctured {X : FrobeniusPoints H} (C : Slice X p q t)
    (l : Listed X) (un : C.Unramified) (tame : FiniteTame C.omitPlaces (j.comp C.map))
    (hl : (ℓ : C.k) ≠ 0) : PuncturedTest j X.forward p ℓ where
  k := C.k
  K := C.K
  global := C.global
  hp := C.hp
  hl := hl
  map := C.map
  cont := C.cont
  cut := C.omitPlaces
  outside := un
  images v hv g hg := C.images_forward l un ⟨v,hv,g,hg,1,one_pos,pow_one _⟩
  orders := by
    obtain ⟨r,hr,_,h⟩ := tame.orders
    exact ⟨r,hr,h⟩

/-- Conjugating the chosen inertia element allows the base path to
the puncture to be chosen independently of the group presentation. -/
def SeenInertia (j : H →* U) (D : Set H) (p ℓ : ℕ) (x : H) : Prop :=
  ∃ (C : PuncturedTest j D p ℓ) (v : P C.k C.K) (g : GK C.K),
    g ∈ (places C.k C.K).inertia v ∧ IsConj (C.map g) x

def GeneratedByInertia (j : H →* U) (D : Set H) (p ℓ : ℕ) : Prop :=
  (j.ker : Set H) ⊆ closure (Subgroup.normalClosure
    {x | j x = 1 ∧ SeenInertia j D p ℓ x} : Set H)

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem GeneratedByInertia.id (D : Set H) (p ℓ : ℕ) :
    GeneratedByInertia (MonoidHom.id H) D p ℓ := by
  intro x hx
  change x = 1 at hx
  subst x
  exact subset_closure (Subgroup.one_mem _)

theorem SeenInertia.trivial {x : H} (h : SeenInertia j D p ℓ x) (hx : j x = 1)
    (c : PlaceContinuous κ.toRingHom (pull π j)) (d : PlaceContinuous ι.toRingHom τ)
    (pur : ∀ y ∈ D, PureAt (pull π j) y)
    (eq : ∀ y ∈ D, ((pull π j) y).charpoly = (τ y).charpoly) :
    τ x = 1 := by
  obtain ⟨C,v,g,hg,conj⟩ := h
  have a : OpenPure C.cut (pull (pull π j) C.map) := by
    refine ⟨?_,fun w hw z hz => pur _ (C.images w hw z hz)⟩
    intro w hw z hz
    change π (j (C.map z)) = 1
    rw [C.outside w hw z hz,map_one,map_one]
  have b : OpenPure C.cut (pull τ C.map) := by
    constructor
    · intro w hw z hz
      change τ (C.map z) = 1
      rw [C.outside w hw z hz,map_one]
    intro w hw z hz u hu
    change u ∈ (τ (C.map z)).charpoly.roots at hu
    rw [← eq _ (C.images w hw z hz)] at hu
    exact a.pure w hw z hz u hu
  obtain ⟨r,hr,k⟩ := C.orders
  have keep := curveTheorems.factors.inertia C.global C.hp C.hl (c.comp C.cont)
    (d.comp C.cont) a b (fun w hw z hz => eq _ (C.images w hw z hz)) hr (by
      intro w hw z hz
      change π (j (C.map (z^r))) = 1
      rw [k w hw z hz,map_one])
  have e : j (C.map g) = 1 := by
    have t := j.map_isConj conj
    rw [hx] at t
    exact isConj_one_left.mp t
  have f : τ (C.map g) = 1 := keep v g hg (by
    change π (j (C.map g)) = 1
    rw [e,map_one])
  have t := τ.map_isConj conj
  rw [f] at t
  exact isConj_one_right.mp t

variable [TopologicalSpace U] [CompactSpace H] [T2Space U]

theorem GeneratedByInertia.factor (h : GeneratedByInertia j D p ℓ)
    (cj : Continuous j) (sj : Function.Surjective j)
    (c : PlaceContinuous κ.toRingHom (pull π j)) (d : PlaceContinuous ι.toRingHom τ)
    (pur : ∀ y ∈ D, PureAt (pull π j) y)
    (eq : ∀ y ∈ D, ((pull π j) y).charpoly = (τ y).charpoly) :
    ∃ σ : Representation ℂ U V, PlaceContinuous ι.toRingHom σ ∧ pull σ j = τ := by
  obtain ⟨σ,cσ,e⟩ := Curve.factor_of_generators j cj sj τ d h
    (fun _ hx => hx.2.trivial hx.1 c d pur eq)
  exact ⟨σ,cσ,MonoidHom.ext e⟩

end CatLib.Frobenius.Gln
