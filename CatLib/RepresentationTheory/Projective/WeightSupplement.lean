/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:05:51 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightImplementer

/-! # The regular-coset test for a supplement

Suppose G = KH, K is normal and K ∩ H = A. For x in H, remove the
inner action on the algebra of K by putting z = ρ(x)⁻¹u. If x is regular
in H and u commutes with its centralizer modulo A, then z is fixed by
the whole centralizer of x modulo K. Pairing the conjugacy sum with
z⁻¹ counts that subgroup. Full ramification forces x into A.
-/

public section
namespace CatLib.ProjectiveRep.WeightModel

open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K H : Subgroup E} {χ : E → kˣ}
    {D : Type*} [Ring D] [Algebra k D] (M : WeightModel G A χ D) {x : E} {u : Dˣ}

/-- The coefficient at A vanishes on any coset disjoint from K,
even after multiplication on both sides by elements of its algebra. -/
theorem trace_outside (ak : A ≤ K) (kg : K ≤ G) {s : E} (hs : s ∈ G) (out : s ∉ K)
    {v w : D} (hv : v ∈ M.space K) (hw : w ∈ M.space K) :
    M.τ (v * M.ρ s * w) = 0 := by
  induction v, hv using M.induction with
  | base a ha =>
    induction w, hw using M.induction with
    | base b hb =>
      have hit := G.mul_mem (kg ha) hs
      rw [← M.mul (kg ha) hs, ← M.mul hit (kg hb)]
      exact M.vanish (G.mul_mem hit (kg hb)) fun h =>
        out ((K.mul_mem_cancel_left ha).mp ((K.mul_mem_cancel_right hb).mp (ak h)))
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, map_add, a, b, zero_add]
    | smul c _ _ a => rw [mul_smul_comm, map_smul, a, smul_zero]
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul, add_mul, map_add, a, b, zero_add]
  | smul c _ _ a => rw [smul_mul_assoc, smul_mul_assoc, map_smul, a, smul_zero]

/-- The operator with inner part removed commutes with K. -/
theorem implements_commute (kg : K ≤ G) (hx : x ∈ G) (impl : M.Implements K x u)
    {b : E} (hb : b ∈ K) : Commute (M.ρ b) (M.ρ x⁻¹ * (u : D)) := by
  change M.ρ b * _ = _ * M.ρ b
  rw [mul_assoc (M.ρ x⁻¹), impl.act b hb, M.conj_eq hx (kg hb),
    ← mul_assoc (M.ρ x⁻¹), ← mul_assoc (M.ρ x⁻¹), ← mul_assoc (M.ρ x⁻¹), M.inv_mul hx,
    one_mul, mul_assoc]

/-- Centralization modulo K reduces to centralization modulo A in H
after removing the factor in K. -/
private theorem commute_supplement (kg : K ≤ G) (hg : H ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (inter : K ⊓ H = A)
    (factor : ∀ g ∈ G, ∃ b ∈ K, ∃ h ∈ H, b * h = g)
    (hx : x ∈ H) (reg : RegularOver H A χ x) (impl : M.Implements K x u)
    (cen : ∀ y ∈ H, ⁅y, x⁆ ∈ A → Commute (M.ρ y) (u : D))
    {g : E} (gg : g ∈ G) (hit : ⁅g, x⁆ ∈ K) :
    Commute (M.ρ g) (M.ρ x⁻¹ * (u : D)) := by
  obtain ⟨b, hb, h, hh, rfl⟩ := factor g gg
  have bx : ⁅b, x⁆ ∈ K := le_normalizer_iff_commutator_le_left.mp nk
    (commutator_mem_commutator hb (hg hx))
  rw [commutatorElement_mul_left_eq_conj_mul] at hit
  have mem : ⁅h, x⁆ ∈ A := by
    rw [← inter]
    exact ⟨(mem_normalizer_iff.mp (nk (kg hb)) _).mpr ((K.mul_mem_cancel_right bx).mp hit),
      H.commutator_le_self (commutator_mem_commutator hh hx)⟩
  have c := M.commutator (hg hh) (hg hx) mem
  rw [M.conj_eq (hg hh) (hg hx), reg _ hh mem, Units.val_one, one_smul] at c
  have inv : Commute (M.ρ h) (M.ρ x⁻¹) := by
    have eq := congrArg (fun z => z * M.ρ h) c
    change M.ρ h * M.ρ x * M.ρ h⁻¹ * M.ρ h = M.ρ x * M.ρ h at eq
    rw [mul_assoc _ (M.ρ h⁻¹), M.inv_mul (hg hh), mul_one] at eq
    have e := congrArg (fun z => M.ρ x⁻¹ * z * M.ρ x⁻¹) eq
    change M.ρ x⁻¹ * (M.ρ h * M.ρ x) * M.ρ x⁻¹ =
      M.ρ x⁻¹ * (M.ρ x * M.ρ h) * M.ρ x⁻¹ at e
    rw [mul_assoc, mul_assoc (M.ρ h), M.mul_inv (hg hx), mul_one,
      ← mul_assoc (M.ρ x⁻¹) (M.ρ x), M.inv_mul (hg hx), one_mul] at e
    exact e.symm
  rw [M.mul (kg hb) (hg hh)]
  exact (M.implements_commute kg (hg hx) impl hb).mul_left (inv.mul_right (cen h hh mem))

/-- The preimage in G of the centralizer of x modulo K. -/
private def modCentralizer (nk : G ≤ normalizer (K : Set E)) (x : E) : Subgroup E where
  carrier := {g | g ∈ G ∧ ⁅g, x⁆ ∈ K}
  one_mem' := ⟨G.one_mem, by rw [commutatorElement_one_left]; exact K.one_mem⟩
  mul_mem' := by
    rintro g h ⟨hg, gx⟩ ⟨hh, hx⟩
    refine ⟨G.mul_mem hg hh, ?_⟩
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact K.mul_mem ((mem_normalizer_iff.mp (nk hg) _).mp hx) gx
  inv_mem' := by
    rintro g ⟨hg, gx⟩
    refine ⟨G.inv_mem hg, ?_⟩
    rw [commutatorElement_inv_left, ← commutatorElement_inv g x]
    exact (mem_normalizer_iff''.mp (nk hg) _).mp (K.inv_mem gx)

/-- Pair the conjugacy sum with the inverse of ρ(x)⁻¹u. The terms
off the centralizer vanish and all remaining terms contribute one. -/
theorem mem_of_commuting_implementer [Finite E] (ak : A ≤ K) (kg : K ≤ G)
    (hg : H ≤ G) (nk : G ≤ normalizer (K : Set E)) (inter : K ⊓ H = A)
    (factor : ∀ g ∈ G, ∃ b ∈ K, ∃ h ∈ H, b * h = g)
    (ram : NoRegularCosets G A χ) (ord : (Nat.card G : k) ≠ 0)
    (hx : x ∈ H) (reg : RegularOver H A χ x) (impl : M.Implements K x u)
    (cen : ∀ y ∈ H, ⁅y, x⁆ ∈ A → Commute (M.ρ y) (u : D)) : x ∈ A := by
  let := Fintype.ofFinite G
  let C := modCentralizer nk x
  have cg : C ≤ G := fun _ h => h.1
  let z := M.ρ x⁻¹ * (u : D)
  let v := (↑u⁻¹ : D) * M.ρ x
  have xg := hg hx
  have inv := G.inv_mem xg
  have count : M.τ (v * M.avg G z) = (Nat.card C : k) • (1 : k) := by
    rw [avg, Finset.mul_sum, map_sum]
    apply sum_on cg
    · intro g h
      have comm : M.ρ g.val * z = z * M.ρ g.val :=
        (M.commute_supplement kg hg nk inter factor hx reg impl cen g.property h.2).eq
      rw [comm, mul_assoc z, M.mul_inv g.property, mul_one]
      dsimp only [v, z]
      rw [mul_assoc, ← mul_assoc (M.ρ x), M.mul_inv xg, one_mul, Units.inv_mul, M.unit]
    · intro g out
      have miss : ⁅x, g.val⁆ ∉ K := fun hit =>
        out ⟨g.property, commutatorElement_inv x g.val ▸ K.inv_mem hit⟩
      have mem := G.commutator_le_self (commutator_mem_commutator xg g.property)
      have zero := M.trace_outside ak kg mem miss impl.inv
        (M.conj_mem g.property (nk g.property) kg impl.mem)
      rw [commutatorElement_def, M.mul (G.mul_mem (G.mul_mem xg g.property) inv)
        (G.inv_mem g.property), M.mul (G.mul_mem xg g.property) inv, M.mul xg g.property] at zero
      have cancel (a : D) : M.ρ g.val⁻¹ * (M.ρ g.val * a) = a := by
        rw [← mul_assoc, M.inv_mul g.property, one_mul]
      simpa only [v, z, mul_assoc, cancel] using zero
  by_contra outside
  have miss : x⁻¹ ∉ K := fun h => outside (inter.le ⟨K.inv_mem_iff.mp h, hx⟩)
  have tz : M.τ z = 0 := by
    simpa only [one_mul] using M.trace_outside ak kg inv miss (M.one_mem K) impl.mem
  have mem : z ∈ M.space G := M.mul_mem le_rfl (M.mem inv) (M.mono kg impl.mem)
  rw [M.avg_eq le_rfl ram mem, tz, zero_smul, smul_zero, mul_zero, map_zero,
    smul_eq_mul, mul_one] at count
  exact card_ne cg ord count.symm

end CatLib.ProjectiveRep.WeightModel
