/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:02:19 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.OddSection

/-! # A common commutator scalar on an orbit

If all the conjugates in the orbit of b under a supplement T have
the same commutator scalar with x, their ordered product supplies a
fixed coset whose scalar is raised to the order of T. This uses just one
ordered product, so the exponent does not acquire a factor of two.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P Z T : Subgroup E} {χ : E → kˣ}
    (w : InvariantWeight G A χ)

include w

/-- If the conjugation discrepancy has weight one on the translated
coset, translating b by t preserves its commutator scalar with x. -/
theorem orbit_factor_of_trivial_discrepancy {x t b : E} (ht : t ∈ G) (mem : ⁅x,b⁆ ∈ A)
    (disc : WeightFactor A χ (conj ⁅x,t⁆ (conj t (conj x b))) (conj t (conj x b)) 1) :
    WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆) := by
  have eq : conj x (conj t b) = conj ⁅x,t⁆ (conj t (conj x b)) := by
    rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul,
      ← MulAut.mul_apply, ← map_mul, ← conj_eq_commutatorElement_mul,
      conj_apply x t, inv_mul_cancel_right]
  have first : WeightFactor A χ (conj x (conj t b)) (conj t (conj x b)) 1 := eq.symm ▸ disc
  have second : WeightFactor A χ (conj t (conj x b)) (conj t b) (χ ⁅x,b⁆) := by
    refine ⟨_, w.conj_mem ht mem, w.invariant ht mem, ?_⟩
    rw [← map_mul, ← conj_eq_commutatorElement_mul]
  simpa only [one_mul] using first.trans second w

variable [Finite E]

/-- A fixed coset realizing a prescribed power of the scalar. -/
theorem exists_norm_factor (kg : K ≤ G) (nk : G ≤ normalizer (K : Set E))
    (ab : ⁅K,K⁆ ≤ A) (zg : Z ≤ G) (prod : A ⊔ T = Z)
    {x b : E} (hb : b ∈ K)
    (step : ∀ t ∈ T, WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆)) :
    ∃ u ∈ K ⊓ normalizer (Z : Set E), χ ⁅x,u⁆ = χ ⁅x,b⁆ ^ Nat.card T := by
  classical
  let := Fintype.ofFinite T
  have tg : T ≤ G := (le_sup_right.trans prod.le).trans zg
  let f : T → K := fun t => ⟨conj t.val b, (mem_normalizer_iff.mp (nk (tg t.property)) _).mp hb⟩
  let s := (Finset.univ : Finset T).toList
  let u := (s.map f).prod
  have fix (v : T) : ⁅v.val, u.val⁆ ∈ A := by
    refine (w.paired_mem (t := v.val) kg ab f (Equiv.mulLeft v) ?_).1
    intro t
    change conj v.val (conj t.val b) = conj (v.val * t.val) b
    rw [map_mul, MulAut.mul_apply]
  have norm : u.val ∈ normalizer (Z : Set E) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    apply Subgroup.eq_of_le_of_card_ge _ (card_map_of_injective
      (f := (conj u.val : E →* E)) (K := Z) (conj u.val).injective).ge
    rw [← prod, Subgroup.map_sup, mem_normalizer_iff_map_conj_eq.mp (w.normal (kg u.property))]
    refine sup_le le_sup_left ?_
    rintro _ ⟨t, ht, rfl⟩
    change conj u.val t ∈ A ⊔ T
    rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv]
    exact (A ⊔ T).mul_mem (mem_sup_left (A.inv_mem (fix ⟨t, ht⟩))) (mem_sup_right ht)
  refine ⟨u.val, ⟨u.property, norm⟩, ?_⟩
  obtain ⟨a, _, eq, h⟩ :=
    w.word_factor (t := x) (f := f) (g := f) kg s (fun t => step _ t.property)
  change conj x u.val = a * u.val at h
  change χ (conj x u.val * u.val⁻¹) = _
  rw [h, mul_inv_cancel_right, eq, show s.length = Fintype.card T from Finset.length_toList _,
    Nat.card_eq_fintype_card]

/-- An ordered product suffices when all conjugates in the orbit
contribute the same scalar. -/
theorem commutator_power_of_orbit_factor (kg : K ≤ G) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (prod : A ⊔ T = P) (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G) (hb : b ∈ K)
    (step : ∀ t ∈ T, WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆)) :
    χ ⁅x,b⁆ ^ Nat.card T = 1 := by
  obtain ⟨u, hu, eq⟩ := w.exists_norm_factor kg nk ab pg prod hb step
  have hit : u ∈ A := fixed.le ⟨hu.1, kg hu.1, hu.2⟩
  exact eq.symm.trans (w.commutator hx hit)

/-- Combining the orbit bound with the order of the section removes
the p-power when the action has no nontrivial fixed cosets. -/
theorem commutator_of_orbit_factor {p n : ℕ} [hp : Fact p.Prime]
    (ak : A ≤ K) (kg : K ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G)
    (step : ∀ t ∈ P, WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆))
    (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) : χ ⁅x,b⁆ = 1 := by
  obtain ⟨Q⟩ := Sylow.nonempty (p := p) (G := P)
  let T := Q.1.map P.subtype
  have tp : T ≤ P := map_subtype_le _
  have prod : A ⊔ T = P := sup_sylow_of_relIndex_pow ap pp Q
  have pow := w.commutator_power_of_orbit_factor kg pg nk ab prod fixed hx hb
    (fun t ht => step t (tp ht))
  obtain ⟨r, card⟩ := (show IsPGroup p T from Q.2.map P.subtype).exists_card_eq
  rw [card] at pow
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((hp.out.coprime_iff_not_dvd.mpr cop).pow_left r) (orderOf_dvd_of_pow_eq_one pow)
    (orderOf_dvd_of_pow_eq_one (w.commutator_pow_index ak kg hx hb mem)))

end CatLib.ProjectiveRep.InvariantWeight
