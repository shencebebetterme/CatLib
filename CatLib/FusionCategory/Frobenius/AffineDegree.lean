/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:13:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteFieldDegree
public import CatLib.FusionCategory.Frobenius.AffineRamification
public import Mathlib.FieldTheory.Finite.Valuation

/-! # The degree homomorphism on a principal open

Restriction to the algebraic closure of the constant field defines a
continuous homomorphism to the profinite integers. It kills inertia and
takes the expected values on the Frobenius classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set
namespace NormalExtension

variable {R k F L : Type} [CommRing R] [Field k] [Finite k] {P : NormalExtension R}

/-- A copy of the algebraic closure of the constant field, with
trivial action on the original finite field. -/
structure Constants (P : NormalExtension R) (k : Type) [Field k] where
  i : AlgebraicClosure k →+* P.S
  base : ∀ (g : P.G) (a : k), g • i (algebraMap k _ a) = i (algebraMap k _ a)

/-- The normalization contains the whole constant field extension. -/
def constants [IsDomain R] [IsIntegrallyClosed R] (f : k →+* R) :
    Constants (generic R) k := by
  let := f.toAlgebra
  let := ((algebraMap R (Sep R)).comp f).toAlgebra
  let : IsScalarTower k R (Sep R) := IsScalarTower.of_algebraMap_eq' rfl
  let j : AlgebraicClosure k →ₐ[k] Sep R := IsSepClosed.lift
  let i := j.toRingHom.codRestrict (integralClosure R (Sep R))
    (fun x => ((Algebra.IsIntegral.isIntegral (R := k) x).map j).tower_top (A := R))
  refine ⟨i,fun g x => ?_⟩
  have e : i (algebraMap k _ x) = algebraMap R (LiftRing R) (f x) :=
    Subtype.ext (j.commutes x)
  exact (congrArg (fun a : LiftRing R => (show Deck R from g) • a) e).trans
    ((deck_base g _).trans e.symm)

namespace Constants

variable (C : Constants P k)

theorem action (g : P.G) : ∃ z : ProInt,
    ∀ x : AlgebraicClosure k, C.i (profinitePower k z x) = g • C.i x := by
  let j := algebraMap P.S (FractionRing P.S)
  let u := j.comp ((MulSemiringAction.toRingHom P.G P.S g).comp C.i)
  let v := j.comp C.i
  obtain ⟨a,h⟩ := conjugate_lifts (G := Absolute k)
    (fun x => generic_locally_constant (K := k) x) u v (by
      intro x hx
      obtain ⟨y,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) x).mpr hx
      exact congrArg j (C.base g y))
  obtain ⟨z,rfl⟩ := (profinitePower k).surjective a
  exact ⟨z,fun x => IsFractionRing.injective P.S (FractionRing P.S) (h x)⟩

theorem unique {z w : ProInt}
    (h : ∀ x : AlgebraicClosure k, C.i (profinitePower k z x) = C.i (profinitePower k w x)) :
    z = w :=
  (profinitePower k).injective (AlgEquiv.ext fun x => C.i.injective (h x))

def degree : P.G →* ProInt where
  toFun g := (C.action g).choose
  map_one' := C.unique fun x => by rw [(C.action 1).choose_spec,one_smul,map_one]; rfl
  map_mul' g b := C.unique fun x => by
    rw [(C.action (g*b)).choose_spec,map_mul,AlgEquiv.mul_apply,
      (C.action g).choose_spec,(C.action b).choose_spec,mul_smul]

theorem acts (g : P.G) (x : AlgebraicClosure k) :
    C.i (profinitePower k (C.degree g) x) = g • C.i x :=
  (C.action g).choose_spec x

theorem continuous_degree : Continuous C.degree := by
  apply continuous_of_isClosed_graph
  have e : (C.degree : P.G → ProInt).graph = {p : P.G × ProInt |
      ∀ x : AlgebraicClosure k, C.i (profinitePower k p.2 x) = p.1 • C.i x} := by
    ext ⟨g,z⟩
    change C.degree g = z ↔ ∀ x : AlgebraicClosure k, C.i (profinitePower k z x) = g • C.i x
    constructor
    · rintro rfl
      exact C.acts _
    intro h
    exact C.unique fun x => (C.acts g x).trans (h x).symm
  rw [e,Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  have u := ((generic_locally_constant (K := k) x).comp_continuous
    ((profinitePower k).continuous.comp (continuous_snd (X := P.G)))).comp C.i
  have v := (P.locally (C.i x)).comp_continuous (continuous_fst (Y := ProInt))
  have w := ((u.prodMk v).comp fun z => z.1 - z.2).isClosed_fiber 0
  simpa only [Function.comp_def,sub_eq_zero] using! w

theorem degree_of_frob [Field L] (y : P.S →+* L) {n : ℕ} {b : P.G}
    (h : ∀ s, y (b • s) = y s ^ (Nat.card k ^ n)) : C.degree b = frobenius ^ n := by
  apply (profinitePower k).injective
  apply AlgEquiv.ext
  intro x
  apply (y.comp C.i).injective
  rw [RingHom.comp_apply,RingHom.comp_apply,C.acts,h,profinitePower_at,map_pow,map_pow]

theorem unramified (D : R) : P.Unramified D C.degree := by
  rintro b ⟨L,f,y,_,e⟩
  simpa only [pow_zero] using C.degree_of_frob (n := 0) y (b := b)
    (fun s => by rw [e,pow_zero,pow_one])

theorem at_point [Field F] [Finite F] (x : R →+* F) {n : ℕ} (e : Nat.card F = Nat.card k ^ n) :
    C.degree (P.atPoint x).g = frobenius ^ n :=
  C.degree_of_frob (P.atPoint x).point fun s => by rw [(P.atPoint x).fr,e]

variable {J : Type} {M : NormalExtension (MvPolynomial J k)} (H : Constants M k)
  {t : ℕ} [Fact t.Prime] [CharP k t] {D : MvPolynomial J k}
  {A : Type} [Group A] {π : M.G →* A}

theorem classes (u : M.Unramified D π) {d : A →* ProInt} (e : ∀ g, d (π g) = H.degree g)
    (n : ℕ+) (x : Point D t n) :
    d ((u.classes t).frob n x) = (frobenius ^ n.val)⁻¹ := by
  change d (π (M.atPoint (evalPoint x)).g)⁻¹ = _
  rw [map_inv,e,H.at_point _ (FiniteField.natCard_extension k t n.val)]

private theorem value_of_constant [Field L] (y : AlgebraicClosure k →+* L)
    (w : ValuationSubring L) (x : AlgebraicClosure k) (nz : x ≠ 0) : w.valuation (y x) = 1 := by
  let E := IntermediateField.adjoin k {x}
  have : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := k) x)
  have : Finite E := Module.finite_of_finite k
  let := (y.comp E.val.toRingHom).toAlgebra
  let z : E := ⟨x,IntermediateField.mem_adjoin_simple_self _ _⟩
  exact FiniteField.valuation_algebraMap_eq_one w.valuation z (fun h => nz (congrArg Subtype.val h))

/-- Every valuation inertia element is geometric, including over the boundary. -/
theorem valuation_inertia {D : R} (g : P.G) (hg : g ∈ P.valuationInertia D) : C.degree g = 1 := by
  obtain ⟨L,field,y,v,σ,_,_,hv,eq⟩ := hg
  apply (profinitePower k).injective
  apply AlgEquiv.ext
  intro x
  rw [map_one,AlgEquiv.one_apply]
  have m : y (C.i x) ∈ v := by
    rw [← v.valuation_le_one_iff]
    by_cases z : x = 0
    · simp [z]
    exact (value_of_constant (y.comp C.i) v x z).le
  by_contra bad
  have e := value_of_constant (y.comp C.i) v _ (sub_ne_zero.mpr bad)
  rw [map_sub,RingHom.comp_apply,RingHom.comp_apply,C.acts,eq] at e
  exact (hv _ m).ne e

theorem surjective (x : R →+* k) : Function.Surjective C.degree := by
  have h : C.degree (P.atPoint x).g = frobenius := by
    simpa using C.at_point x (n := 1) (pow_one _).symm
  have closed : IsClosed (C.degree.range : Set ProInt) := (isCompact_range C.continuous_degree).isClosed
  intro z
  exact proInt_induction (C := (· ∈ C.degree.range)) closed C.degree.range.one_mem
    (fun _ _ => C.degree.range.mul_mem) (fun _ => C.degree.range.inv_mem) ⟨_,h⟩ z

/-- Degree descends to the arithmetic group of the principal open. -/
theorem on_open (D : R) :
    ∃ d : P.Fundamental D →* ProInt, Continuous d ∧ ∀ g, d (P.project D g) = C.degree g :=
  (C.unramified D).factor C.continuous_degree

theorem on_bounded (D : R) (r : ℕ) :
    ∃ d : P.Bounded D r →* ProInt, Continuous d ∧
      ∀ g, d (P.bound D r (P.project D g)) = C.degree g := by
  obtain ⟨f,c,e⟩ := C.on_open D
  have h : P.Orders D (f.comp (P.project D)) r := by
    intro b m
    rw [MonoidHom.comp_apply,e,map_pow,C.valuation_inertia _ m,one_pow]
  obtain ⟨d,cd,a⟩ := h.factor c
  exact ⟨d,cd,fun g => (a _).trans (e g)⟩

end Constants
end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
