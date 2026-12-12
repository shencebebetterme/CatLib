module

public import CatLib.RepresentationTheory.Projective.OddSection

/-! # The commutator scalar for a centralizing action

Suppose P/A has no nonidentity fixed point on the abelian section K/A.
If x centralizes P/A and fixes bA, each conjugate of b under P has
the same commutator scalar with x. An ordered product over a Sylow
supplement of A is therefore enough to kill the scalar. In particular,
the argument also applies to sections of even order.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P T : Subgroup E} {χ : E → kˣ}
    (w : InvariantWeight G A χ)

include w

/-- Conjugation by a member of A contributes no scalar on G. -/
theorem factor_conj_of_mem {a z : E} (ha : a ∈ A) (hz : z ∈ G) :
    WeightFactor A χ (conj a z) z 1 := by
  have mem : ⁅z,a⁆ ∈ A := A.mul_mem (w.conj_mem hz ha) (A.inv_mem ha)
  refine ⟨⁅z,a⁆⁻¹, A.inv_mem mem, ?_, ?_⟩
  · rw [w.inv mem, w.commutator hz ha, inv_one]
  · rw [commutatorElement_inv, conj_eq_commutatorElement_mul]

/-- The commutator weight on a fixed coset is unchanged on conjugating
that coset by an element centralizing x modulo A. -/
theorem central_orbit_factor {x t b : E} (hx : x ∈ G) (ht : t ∈ G) (hb : b ∈ G)
    (cen : ⁅x,t⁆ ∈ A) (mem : ⁅x,b⁆ ∈ A) :
    WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆) := by
  have hx' : conj x b ∈ G := G.mul_mem (G.mul_mem hx hb) (G.inv_mem hx)
  have ht' : conj t (conj x b) ∈ G := G.mul_mem (G.mul_mem ht hx') (G.inv_mem ht)
  have eq : conj x (conj t b) = conj ⁅x,t⁆ (conj t (conj x b)) := by
    rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul,
      ← MulAut.mul_apply, ← map_mul, ← conj_eq_commutatorElement_mul]
    rw [conj_apply x t, inv_mul_cancel_right]
  have factor : WeightFactor A χ (conj t (conj x b)) (conj t b) (χ ⁅x,b⁆) := by
    refine ⟨_, w.conj_mem ht mem, w.invariant ht mem, ?_⟩
    rw [← map_mul, ← conj_eq_commutatorElement_mul]
  rw [eq]
  simpa only [one_mul] using (w.factor_conj_of_mem cen ht').trans factor w

variable [Finite E]

/-- The order of the supplement kills the scalar, without the extra
factor of two needed for permutations of the orbit by x. -/
theorem commutator_central_power (kg : K ≤ G) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (prod : A ⊔ T = P) (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G) (cen : ∀ t ∈ T, ⁅x,t⁆ ∈ A) (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) :
    χ ⁅x,b⁆ ^ Nat.card T = 1 := by
  classical
  let := Fintype.ofFinite T
  have tg : T ≤ G := (le_sup_right.trans prod.le).trans pg
  let f : T → K := fun t => ⟨conj t.val b, (mem_normalizer_iff.mp (nk (tg t.property)) _).mp hb⟩
  let s := (Finset.univ : Finset T).toList
  have hit : (s.map f).prod.val ∈ A := by
    apply w.mem_of_fixed_mod kg prod fixed (s.map f).prod.property
    intro u
    refine (w.paired_mem (t := u.val) kg ab f (Equiv.mulLeft u) ?_).1
    intro t
    change conj u.val (conj t.val b) = conj (u.val * t.val) b
    rw [map_mul, MulAut.mul_apply]
  have step (t : T) : WeightFactor A χ (conj x (f t).val) (f t).val (χ ⁅x,b⁆) :=
    w.central_orbit_factor hx (tg t.property) (kg hb) (cen _ t.property) mem
  have h := (w.word_factor (t := x) (f := f) (g := f) kg s step).val w hit
  rw [w.invariant hx hit, show s.length = Fintype.card T from Finset.length_toList _,
    ← Nat.card_eq_fintype_card] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

/-- Vanishing on the x-fixed cosets of K/A when x centralizes P/A.
Only the coprimality of [K:A] with p is required. -/
theorem commutator_central {p n : ℕ} [hp : Fact p.Prime]
    (ak : A ≤ K) (kg : K ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G) (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A) (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) :
    χ ⁅x,b⁆ = 1 := by
  obtain ⟨Q⟩ := Sylow.nonempty (p := p) (G := P)
  let T := Q.1.map P.subtype
  have tp : T ≤ P := map_subtype_le _
  have pgp : IsPGroup p T := Q.2.map P.subtype
  have prod : A ⊔ T = P := sup_sylow_of_relIndex_pow ap pp Q
  have pow := w.commutator_central_power kg pg nk ab prod fixed hx
    (fun t ht => cen t (tp ht)) hb mem
  obtain ⟨r, card⟩ := pgp.exists_card_eq
  rw [card] at pow
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((hp.out.coprime_iff_not_dvd.mpr cop).pow_left r) (orderOf_dvd_of_pow_eq_one pow)
    (orderOf_dvd_of_pow_eq_one (w.commutator_pow_index ak kg hx hb mem)))

end CatLib.ProjectiveRep.InvariantWeight
