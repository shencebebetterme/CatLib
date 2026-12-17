/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 10:35:05 +08:00
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # Class operators and divisibility of irreducible character degrees

The class-sum argument for EGNO Corollary 9.3.6 over an
algebraically closed field of characteristic zero.
-/

@[expose] public section
namespace CatLib.FiniteGroupCharacter

open scoped Classical MonoidAlgebra
noncomputable section
variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

/-- A central coefficient function gives an intertwiner by averaging the representation
operators. Commutation follows by conjugating the index of the sum. -/
noncomputable def classAverage (ρ : Representation k G V) (Γ : G → k)
    (hΓ : ∀ g h, Γ (h*g*h⁻¹) = Γ g) : ρ.IntertwiningMap ρ where
  toLinearMap := ∑ g, (Γ g) • ρ g
  isIntertwining' h := by
    change (∑ g, (Γ g) • ρ g) * ρ h = ρ h * ∑ g, (Γ g) • ρ g
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
    symm
    apply Fintype.sum_equiv (MulAut.conj h).toEquiv
    intro g
    change Γ g • ρ (h*g) = Γ (h*g*h⁻¹) • ρ ((h*g*h⁻¹)*h)
    rw [hΓ, inv_mul_cancel_right]

/-- Complex averaging with conjugated weights, in the character inner-product convention. -/
def weightedAverage [Module ℂ V] (ρ : Representation ℂ G V) (Γ : G → ℂ)
    (hΓ : ∀ g h, Γ (h*g*h⁻¹) = Γ g) : ρ.IntertwiningMap ρ :=
  classAverage ρ (fun g => star (Γ g)) fun g h => congrArg star (hΓ g h)

variable [FiniteDimensional k V]

/-- The finite set of elements of the conjugacy class `C`. -/
def classMembers (C : ConjClasses G) : Finset G := Finset.univ.filter (ConjClasses.mk · = C)

omit [Fintype G] in
/-- The character of an irreducible representation in characteristic zero has positive degree. -/
lemma char_degree_ne_zero [CharZero k] (ρ : Representation k G V) [ρ.IsIrreducible] : ρ.character 1 ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  rw [Representation.char_one]
  exact_mod_cast (Module.finrank_pos (R := k) (M := V)).ne'

omit [Fintype G] [FiniteDimensional k V] in
/-- Characters are constant on each class, including when the class is indexed by
a quotient representative chosen by Lean. -/
lemma character_of_class_eq (ρ : Representation k G V) {g h : G}
    (he : ConjClasses.mk g = ConjClasses.mk h) : ρ.character g = ρ.character h := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  exact (ρ.char_conj g a).symm

variable [IsAlgClosed k] [CharZero k]

/-- On an irreducible representation `ρ`, the sum of its operators over the conjugacy
class of `x` acts as the scalar `|C| χ(x) / χ(1)`. -/
theorem class_operator (ρ : Representation k G V) [ρ.IsIrreducible] (x : G) :
    ∑ g ∈ classMembers (ConjClasses.mk x), ρ g =
      (((classMembers (ConjClasses.mk x)).card : k) * ρ.character x / ρ.character 1) • 1 := by
  classical
  let S := classMembers (ConjClasses.mk x)
  let c (g : G) : k := if ConjClasses.mk g = ConjClasses.mk x then 1 else 0
  have hc (g a : G) : c (a*g*a⁻¹) = c g := by
    have he : ConjClasses.mk g = ConjClasses.mk (a*g*a⁻¹) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨a,rfl⟩)
    simp [c, ← he]
  let T := classAverage ρ c hc
  obtain ⟨z,hz⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective T
  have hlin : (∑ g ∈ S, ρ g) = z • 1 := by
    have h : (∑ g, c g • ρ g) = z • 1 :=
      (congrArg Representation.IntertwiningMap.toLinearMap hz).symm
    simpa [c,S,classMembers, Finset.sum_filter, apply_ite, ite_smul] using h
  have htrace := congrArg (LinearMap.trace k V) hlin
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_one] at htrace
  change ∑ g ∈ S, ρ.character g = z * _ at htrace
  have hsum : (∑ g ∈ S, ρ.character g) = (S.card : k) * ρ.character x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro g hg
    exact character_of_class_eq ρ (Finset.mem_filter.mp hg).2
  rw [← ρ.char_one, hsum] at htrace
  rw [hlin]
  congr 1
  exact (eq_div_iff (char_degree_ne_zero ρ)).mpr htrace.symm

/-- A class sum has integer coefficients and belongs to the group ring, which is finite
free over ℤ. Its image, the scalar acting on `ρ`, is therefore an algebraic integer. -/
lemma class_scalar_isIntegral (ρ : Representation k G V) [ρ.IsIrreducible] (x : G) :
    IsIntegral ℤ (((classMembers (ConjClasses.mk x)).card : k) * ρ.character x / ρ.character 1) := by
  classical
  let S := classMembers (ConjClasses.mk x)
  let a : ℤ[G] := ∑ g ∈ S, MonoidAlgebra.single g 1
  let h : ℤ[G] →+* Module.End k V := ρ.asAlgebraHom.toRingHom.comp
    (MonoidAlgebra.mapRingHom G (Int.castRingHom k))
  have ha : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral _
  have hh := ha.map h.toIntAlgHom
  have hm : h a = ∑ g ∈ S, ρ g := by
    simp [h, a, Representation.asAlgebraHom_single, MonoidAlgebra.mapRingHom_single]
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  rw [show h.toIntAlgHom a = h a from rfl, hm, class_operator] at hh
  exact (isIntegral_algebraMap_iff (B := Module.End k V)).mp hh

/-- The class sum contribution to the orthogonality formula, divided by the degree,
is the product of an integral class scalar and an integral character value. -/
private lemma class_contribution_integral (ρ : Representation k G V) [ρ.IsIrreducible]
    (C : ConjClasses G) :
    IsIntegral ℤ (∑ g ∈ classMembers C, ρ.character g * ρ.character g⁻¹ / ρ.character 1) := by
  classical
  induction C using Quotient.inductionOn with
  | _ x =>
    change IsIntegral ℤ (∑ g ∈ classMembers (ConjClasses.mk x), _)
    have common (g : G) (hg : g ∈ classMembers (ConjClasses.mk x)) :
        ρ.character g * ρ.character g⁻¹ / ρ.character 1 =
          ρ.character x * ρ.character x⁻¹ / ρ.character 1 := by
      obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hg).2)
      subst x
      have inv_conj : (a*g*a⁻¹)⁻¹ = a*g⁻¹*a⁻¹ := (map_inv (MulAut.conj a) g).symm
      rw [inv_conj, ρ.char_conj, ρ.char_conj]
    rw [Finset.sum_congr rfl common, Finset.sum_const, nsmul_eq_mul]
    convert (class_scalar_isIntegral ρ x).mul (ρ.isIntegral_character x⁻¹) using 1
    ring

/-- The degree of each irreducible representation of a finite group divides
its order. Class-sum integrality makes the rational quotient an algebraic integer. -/
theorem characterDegreeDividesOrder (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ∣ Fintype.card G := by
  classical
  have hn := char_degree_ne_zero ρ
  have hG : (Fintype.card G : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have orth : (∑ g, ρ.character g * ρ.character g⁻¹) = Fintype.card G := by
    let := invertibleOfNonzero (show (Nat.card G : k) ≠ 0 by rwa [Nat.card_eq_fintype_card])
    have h := ρ.char_orthonormal ρ
    rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, Nat.card_eq_fintype_card] at h
    field_simp at h
    exact h
  have integral : IsIntegral ℤ ((Fintype.card G : k) / ρ.character 1) := by
    rw [← orth, Finset.sum_div, ← Finset.sum_fiberwise Finset.univ ConjClasses.mk]
    exact IsIntegral.sum _ fun C _ => class_contribution_integral ρ C
  let q := (Fintype.card G : ℚ) / Module.finrank k V
  have hq : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (B := k)).mp
    simpa [q, ρ.char_one] using integral
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hnQ : (Module.finrank k V : ℚ) ≠ 0 := by
    rw [ρ.char_one, Nat.cast_ne_zero] at hn
    exact_mod_cast hn
  change (z : ℚ) = (Fintype.card G : ℚ) / Module.finrank k V at hz
  have h : (Fintype.card G : ℤ) = (Module.finrank k V : ℤ) * z := by
    exact_mod_cast ((eq_div_iff hnQ).mp hz).symm.trans (mul_comm _ _)
  exact_mod_cast (show (Module.finrank k V : ℤ) ∣ (Fintype.card G : ℤ) from ⟨z,h⟩)

end
end CatLib.FiniteGroupCharacter
