/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:54:30 +08:00
-/
module

public import CatLib.GroupTheory.OrthogonalNormalizer
public import CatLib.RepresentationTheory.Projective.CentralAction
public import CatLib.RepresentationTheory.Projective.CoprimeWeight

/-! # Detecting commutator scalars in the normalizer

Put H = N_G(P) and suppose K ∩ H = A. Frattini gives G = KH.
If x lies in H and is regular against K, then for every y commuting with x
modulo A, the H-factor of y commutes with x modulo A and gives the same
character value. When K/A is abelian, centralizing P/A suffices for this
regularity against K by the single-product norm argument.
-/

public section
namespace CatLib.ProjectiveRep.CoprimeWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E]
    {G A K P : Subgroup E} {χ : E → kˣ} {p : ℕ} {x y : E}
    (d : CoprimeWeight G A K P χ p)

local notation "H" => G ⊓ normalizer (P : Set E)

include d

/-- The commutator test against G reduces to H for any x in H
which is already regular against K. This step needs no abelian hypothesis. -/
theorem exists_normalizer_commutator_of_regular
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A) (hx : x ∈ H) (hy : y ∈ G) (mem : ⁅y,x⁆ ∈ A)
    (reg : RegularOver K A χ x) :
    ∃ h ∈ H, ⁅h,x⁆ ∈ A ∧ χ ⁅y,x⁆ = χ ⁅h,x⁆ := by
  have : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  obtain ⟨b, hb, h, hh, rfl⟩ := OrthogonalNormalizer.factor_normalizer
    le_rfl d.kg d.pg d.weight.normal d.normal d.normal d.inter pp d.coprime
    (show y ∈ G ⊓ normalizer ((K ⊔ P : Subgroup E) : Set E) from ⟨hy, d.product hy⟩)
  have bx : ⁅b,x⁆ ∈ K :=
    le_normalizer_iff_commutator_le_left.mp d.normal (commutator_mem_commutator hb hx.1)
  have eq : ⁅b*h,x⁆ = conj b ⁅h,x⁆ * ⁅b,x⁆ := commutatorElement_mul_left_eq_conj_mul _ _ _
  rw [eq] at mem ⊢
  have hit : ⁅h,x⁆ ∈ A := by
    rw [← fixed]
    have m := (K.mul_mem_cancel_right bx).mp (d.ak mem)
    exact ⟨(mem_normalizer_iff.mp (d.normal (d.kg hb)) _).mpr m,
      (H).commutator_le_self (commutator_mem_commutator hh hx)⟩
  have cm := d.weight.conj_mem (d.kg hb) hit
  have ba := (A.mul_mem_cancel_left cm).mp mem
  refine ⟨h, hh, hit, ?_⟩
  rw [d.weight.mul cm ba, d.weight.invariant (d.kg hb) hit, reg b hb ba, mul_one]

variable (ab : ⁅K,K⁆ ≤ A) (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
include ab fixed

/-- Centralizing P/A implies regularity against the normal complement
K/A, including when this complement has even order. -/
theorem regular_on_complement_of_central (hx : x ∈ G) (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A) :
    RegularOver K A χ x := by
  have : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  intro b hb mem
  have hit : ⁅x,b⁆ ∈ A := commutatorElement_inv b x ▸ A.inv_mem mem
  rw [← commutatorElement_inv x b, d.weight.inv hit, d.weight.commutator_central d.ak d.kg
    d.ap d.pg d.normal ab pp d.coprime fixed hx cen hb hit, inv_one]

/-- A normalizer witness for every commutator scalar of x centralizing P/A. -/
theorem exists_normalizer_commutator (hx : x ∈ H) (hy : y ∈ G) (mem : ⁅y,x⁆ ∈ A)
    (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A) :
    ∃ h ∈ H, ⁅h,x⁆ ∈ A ∧ χ ⁅y,x⁆ = χ ⁅h,x⁆ :=
  d.exists_normalizer_commutator_of_regular fixed hx hy mem
    (d.regular_on_complement_of_central ab fixed hx.1 cen)

/-- A regular coset of the normalizer centralizing P/A is trivial. -/
theorem mem_of_regular_central (hx : x ∈ H) (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A)
    (reg : RegularOver (H) A χ x) : x ∈ A := by
  apply d.ramified x hx.1
  intro y hy mem
  obtain ⟨h, hh, hit, eq⟩ := d.exists_normalizer_commutator ab fixed hx hy mem cen
  exact eq.trans (reg h hh hit)

end CatLib.ProjectiveRep.CoprimeWeight
