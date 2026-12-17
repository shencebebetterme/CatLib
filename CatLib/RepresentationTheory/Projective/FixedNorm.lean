/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:57:23 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CentralAction
public import CatLib.RepresentationTheory.Projective.WeightRadical

/-! # Nondegeneracy on the fixed section of a coprime action

The subgroup B = K ∩ N(Z) is the inverse image of the fixed points of
Z/A acting on K/A. Given x in B and b in K, take the product of the
conjugates of b over a Sylow supplement T of A in Z. This product is
fixed modulo A, hence lies in B. Its pairing with x is the pairing of
b with x raised to the order of T, which is coprime to [K:A].
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K Z T : Subgroup E} {χ : E → kˣ}

/-- In K the normalizer of Z is precisely the preimage of the fixed
cosets of Z/A on K/A. In particular all of K is fixed exactly when
the action modulo A is trivial. -/
theorem fixed_eq_iff (nk : G ≤ normalizer (K : Set E)) (zg : Z ≤ G)
    (inter : K ⊓ Z = A) : K ⊓ normalizer (Z : Set E) = K ↔ ⁅K,Z⁆ ≤ A := by
  rw [inf_eq_left, le_normalizer_iff_commutator_le_right, ← inter, le_inf_iff]
  exact (and_iff_right (le_normalizer_iff_commutator_le_left.mp (zg.trans nk))).symm

variable [Finite E] (w : InvariantWeight G A χ)
include w

/-- A product over a supplement of A supplies a fixed coset with
a prescribed power of the original pairing value. -/
theorem fixed_norm (kg : K ≤ G) (nk : G ≤ normalizer (K : Set E))
    (ab : ⁅K,K⁆ ≤ A) (zg : Z ≤ G) (prod : A ⊔ T = Z)
    {x b : E} (hx : x ∈ G) (cen : ∀ t ∈ T, ⁅x,t⁆ ∈ A) (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) :
    ∃ u ∈ K ⊓ normalizer (Z : Set E), χ ⁅x,u⁆ = χ ⁅x,b⁆ ^ Nat.card T := by
  have tg : T ≤ G := (le_sup_right.trans prod.le).trans zg
  exact w.exists_norm_factor kg nk ab zg prod hb
    (fun t ht => w.central_orbit_factor hx (tg ht) (kg hb) (cen _ ht) mem)

/-- A nondegenerate pairing remains nondegenerate on the fixed section
of a coprime action, including in even order. -/
theorem full_on_fixed {p n : ℕ} [hp : Fact p.Prime] (ak : A ≤ K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (az : A ≤ Z) (zg : Z ≤ G) (inter : K ⊓ Z = A)
    (pp : A.relIndex Z = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    NoRegularCosets (K ⊓ normalizer (Z : Set E)) A χ := by
  let B := K ⊓ normalizer (Z : Set E)
  have bk : B ≤ K := inf_le_left
  have bb : ⁅B,B⁆ ≤ A := (commutator_mono bk bk).trans ab
  have bz : ⁅B,Z⁆ ≤ A := by
    rw [← inter]
    exact le_inf ((commutator_mono_left bk).trans
      (le_normalizer_iff_commutator_le_left.mp (zg.trans nk)))
      (le_normalizer_iff_commutator_le_right.mp inf_le_right)
  obtain ⟨Q⟩ := Sylow.nonempty (p := p) (G := Z)
  let T := Q.1.map Z.subtype
  have tz : T ≤ Z := map_subtype_le _
  have prod : A ⊔ T = Z := sup_sylow_of_relIndex_pow az pp Q
  obtain ⟨r, card⟩ := (show IsPGroup p T from Q.2.map Z.subtype).exists_card_eq
  intro x hx reg
  have hx' := (w.mem_radical_iff (bk.trans kg) bb).mpr ⟨hx, reg⟩
  have vanish := ((w.mem_orthogonal (bk.trans kg) (bk.trans kg) bb).mp hx').2
  apply full x (bk hx)
  apply ((w.mem_radical_iff kg ab).mp _).2
  apply (w.mem_orthogonal kg kg ab).mpr
  refine ⟨bk hx, fun b hb => ?_⟩
  have mem := ab (commutator_mem_commutator (bk hx) hb)
  obtain ⟨u, hu, eq⟩ := w.fixed_norm kg nk ab zg prod (kg (bk hx))
    (fun _ ht => bz (commutator_mem_commutator hx (tz ht))) hb mem
  rw [vanish u hu, card] at eq
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((hp.out.coprime_iff_not_dvd.mpr cop).pow_left r) (orderOf_dvd_of_pow_eq_one eq.symm)
    (orderOf_dvd_of_pow_eq_one (w.commutator_pow_index ak kg (kg (bk hx)) hb mem)))

end CatLib.ProjectiveRep.InvariantWeight
