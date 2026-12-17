/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:37:45 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.Recoupling
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # The simple squared norm in a rigid integral presentation

The two closed cup-cap diagrams of `Lₐ` have values `1/Fₐ` and `1/Fₐ*`.
Thus the squared norm is a unit at any prime of good reduction. This is
the simple-object obstruction of Etingof and Gelaki, *Reductions of
tensor categories modulo primes*, Proposition 2.4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter FusionChannels FusionMultiplicity
set_option backward.isDefEq.respectTransparency false

namespace FusionMultiplicity.Rules.RigidForm

variable {I M R k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [CommRing R] [Field k] {N : Rules I M} (D : N.RigidForm R)

/-- Vacuum normalization of the zigzag at `a`. -/
def vacuumEntry (a : I) : R := D.data.F a (D.dual a) a a N.vacuum N.vacuum

/-- The inverse of the squared norm is defined over the original ring. -/
def inverseNorm (a : I) : R := D.vacuumEntry a * D.vacuumEntry (D.dual a)

theorem isUnit_inverseNorm (a : I) : IsUnit (D.inverseNorm a) :=
  (D.invertible a).mul (D.invertible (D.dual a))

theorem inverseNorm_map {S : Type} [CommRing S] (f : R →+* S) (a : I) :
    (D.map f).inverseNorm a = f (D.inverseNorm a) := (map_mul f _ _).symm

variable (P : N.RigidForm k)

/-- The actual simple object in degree `a`. -/
abbrev line (a : I) : P.Space := GradedVec.line k a

/-- Duality with a specified identification `b = a*`. -/
@[instance_reducible] def pairing (a b : I) (e : b = P.dual a) :
    ExactPairing (P.line a) (P.line b) :=
  P.data.exactPairingOfVacuum a b (by subst b; exact P.uniqueVac a)
    (by subst b; exact (P.invertible a).ne_zero) (by subst b; exact P.snake a)

/-- The trace of the homogeneous cup followed by the opposite cap. -/
theorem pairing_trace (a b : I) (e : b = P.dual a) (f : a = P.dual b) :
    letI := P.fusion
    pairingTrace k (P.pairing a b e) (P.pairing b a f) = (P.vacuumEntry a)⁻¹ := by
  let := P.fusion
  apply (pairingTrace_eq_iff k _ _ _).mpr
  have h : N.allows a b N.unit N.unitSlot := by
    simpa [← f] using P.uniqueVac b N.unitSlot
  change N.pairCup a b (P.data.F a b a a N.vacuum N.vacuum)⁻¹ ≫ N.pairCap a b =
    (P.vacuumEntry a)⁻¹ • 𝟙 (N.tensorUnit k)
  apply from_line_ext
  change component _ N.unit N.unitGenerator = component _ N.unit N.unitGenerator
  rw [component_comp,pairCup_generator,map_smul,pairCap_generator _ _ _ h,
    component_smul_apply,component_id]
  rw [e,vacuumEntry]

/-- Squared norm of a simple line computed solely from the two vacuum entries. -/
theorem pairing_norm (a : I) :
    letI := P.fusion
    pairingNorm k (P.pairing a (P.dual a) rfl) (P.pairing (P.dual a) a (P.invol a).symm) =
      (P.inverseNorm a)⁻¹ := by
  let := P.fusion
  rw [pairingNorm,pairing_trace,pairing_trace,inverseNorm,mul_inv]

/-- An integer value of a simple squared norm survives every specialization. -/
theorem CanSpecialize.not_dvd_norm {P : N.RigidForm k} {p : ℕ} (h : P.CanSpecialize p)
    (a : I) {n : ℕ} (eq : (P.inverseNorm a)⁻¹ = (n : k)) : ¬ p ∣ n := by
  obtain ⟨T,fg,Q,L,field,fin,ch,f,rfl⟩ := h
  rw [Q.inverseNorm_map] at eq
  have u : IsUnit (n : T) := by
    have e : ↑n * Q.inverseNorm a = (1 : T) := by
      apply Subtype.ext
      change T.val.toRingHom (n : T) * T.val.toRingHom (Q.inverseNorm a) = (1 : k)
      rw [map_natCast,← eq]
      exact inv_mul_cancel₀ ((Q.isUnit_inverseNorm a).map T.val.toRingHom).ne_zero
    exact IsUnit.of_mul_eq_one _ e
  exact fun d => (u.map f).ne_zero (by rw [map_natCast]; exact (CharP.cast_eq_zero_iff L p n).mpr d)

end FusionMultiplicity.Rules.RigidForm
variable {k : Type} [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C] [FusionCategory k C]

/-- The vacuum computation holds for the original simple object through
the monoidal equivalence of a presentation, for any choice `X ≅ X**`. -/
theorem RecouplingPresentation.squaredNorm (P : RecouplingPresentation k C)
    {X : C} [Simple X] (s : X ≅ (doubleDual C).obj X) :
    ∃ a : P.I, squaredNormOfIso k s = (P.form.inverseNorm a)⁻¹ := by
  let := P.form.fusion
  let E := P.equiv
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.functor.Linear k := P.linear
  let : E.functor.Monoidal := P.monoidal
  let : Simple (E.functor.obj (E.inverse.obj X)) := Simple.of_iso (Y := X) (E.counitIso.app X)
  let : Simple (E.inverse.obj X) := E.functor.simple_of_simple_obj _
  obtain ⟨a,⟨e⟩⟩ := GradedVec.line_iso_simple k (G := P.I) (E.inverse.obj X)
  let Y := P.form.line a
  let Z := P.form.line (P.form.dual a)
  let A : ExactPairing Y Z := P.form.pairing a (P.form.dual a) rfl
  let B : ExactPairing Z Y := P.form.pairing (P.form.dual a) a (P.form.invol a).symm
  let t : X ≅ E.functor.obj Y := (E.counitIso.app X).symm ≪≫ E.functor.mapIso e.symm
  refine ⟨a,?_⟩
  exact (pairingNorm_eq_of_iso k (mapExactPairing E.functor Y Z)
    (mapExactPairing E.functor Z Y) t s).symm.trans
      ((pairingNorm_map k E.functor (a := A) (b := B)).trans (P.form.pairing_norm a))

/-- If the squared norm of a simple is an integer `n`, every prime
dividing `n` obstructs every rigid recoupling model of the category. -/
theorem HasRecouplingReduction.not_dvd_squaredNorm {p : ℕ} (h : HasRecouplingReduction k C p)
    {X : C} [Simple X] (s : X ≅ (doubleDual C).obj X)
    {n : ℕ} (eq : squaredNormOfIso k s = n) : ¬ p ∣ n := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨a,ha⟩ := P.squaredNorm s
  exact hP.not_dvd_norm a (ha.symm.trans eq)

end CatLib
