module

public import CatLib.GroupTheory.FiniteAssociators
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Specializing associators and constructing integral gauges

For a finite group and an algebraically closed coefficient field, the
pentagon admits representatives with values in the units of the algebraic
integers. The same representative works at all primes simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

/-- Applying a homomorphism to the values of `ω` preserves the pentagon. -/
theorem IsAssociatorCocycle.map {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    {ω : G → G → G → A} (h : IsAssociatorCocycle ω) (f : A →* B) :
    IsAssociatorCocycle (fun a b c => f (ω a b c)) := by
  intro a b c d
  simpa only [map_mul] using congrArg f (h a b c d)

variable {k : Type*} [Field k]
local notation "O" => integralClosure ℤ k

/-- A torsion unit `z^n = 1` lifts to a unit of the algebraic integers. -/
theorem integral_unit_of_pow_one {z : kˣ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) :
    ∃ t : Oˣ, Units.map (integralClosure ℤ k).val.toMonoidHom t = z := by
  have int (x : kˣ) (hx : x ^ n = 1) : IsIntegral ℤ (x : k) := by
    apply IsIntegral.of_pow hn
    rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
    exact isIntegral_one
  let t : Oˣ := ⟨⟨z, int z h⟩, ⟨↑z⁻¹, int z⁻¹ (by rw [inv_pow, h, inv_one])⟩,
    Subtype.ext z.val_inv, Subtype.ext z.inv_val⟩
  exact ⟨t, Units.ext rfl⟩

/-- A gauge with values in roots of unity gives a cocycle over `O` and
recovers the original class after inclusion `O → k`. -/
theorem IsAssociatorCocycle.integral_representative [IsAlgClosed k] {G : Type*}
    [Group G] [Fintype G] {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) :
    ∃ η : G → G → G → Oˣ, IsAssociatorCocycle η ∧
      AssociatorCohomologous ω (fun a b c => Units.map (integralClosure ℤ k).val.toMonoidHom (η a b c)) ∧
      ∀ a b c, η a b c ^ Fintype.card G = 1 := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨w,hw,hg,t⟩ := h.exists_torsion_representative
  choose η he using fun a b c => integral_unit_of_pow_one Fintype.card_pos (t a b c)
  have inj : Function.Injective (Units.map (integralClosure ℤ k).val.toMonoidHom) :=
    Units.map_injective (fun _ _ h => Subtype.ext h)
  refine ⟨η, ?_, by simpa only [he] using hg, ?_⟩
  · intro a b c d
    apply inj
    simp only [map_mul, he, hw a b c d]
  · intro a b c
    apply inj
    rw [map_pow, he, t, map_one]

universe u
/-- For each rational prime `q`, the algebraic integers of a characteristic-zero
field specialize to an algebraically closed field of characteristic `q`. -/
theorem exists_algebraicInteger_reduction (K : Type u) [Field K] [CharZero K]
    {q : ℕ} (hq : q.Prime) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L q),
      Nonempty (integralClosure ℤ K →+* L) := by
  let : Fact q.Prime := ⟨hq⟩
  let R := integralClosure ℤ K
  let P := Ideal.span ({(q : ℤ)} : Set ℤ)
  obtain ⟨Q,hQ,e⟩ := P.exists_ideal_over_maximal_of_isIntegral (S := R)
    (by
      intro z hz
      have a : z = 0 := FaithfulSMul.algebraMap_injective ℤ R
        ((RingHom.mem_ker.mp hz).trans (map_zero _).symm)
      exact a ▸ P.zero_mem)
  let := Ideal.Quotient.field Q
  let L := AlgebraicClosure (R ⧸ Q)
  let f := (algebraMap (R ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  have h : algebraMap ℤ R (q : ℤ) ∈ Q := by
    change (q : ℤ) ∈ Q.under ℤ
    rw [e]
    exact Ideal.subset_span (Set.mem_singleton _)
  have z : (q : L) = 0 := by
    have x := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa using congrArg (algebraMap (R ⧸ Q) L) x
  exact ⟨L,inferInstance,inferInstance,(CharP.charP_iff_prime_eq_zero hq).mpr z,⟨f⟩⟩

end CatLib
