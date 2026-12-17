/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:47:09 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.MinimalChief
public import CatLib.RepresentationTheory.Projective.WeightRadical
public import CatLib.RepresentationTheory.Projective.SquarefreeNormalizer

/-! # The nilpotent section of a minimal failure is elementary abelian

Every central chief section is a nondegenerate orthogonal summand.
Splitting off such a section inside a minimal offending normal subgroup
propagates the exponent and fixed-point tests to all of K/A. Finally
the radical of the form cannot contain any chief section. Thus only a
fixed-point-free action on a fully ramified elementary abelian 2-group
remains in the coprime correspondence.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace CoprimeWeight
variable {K P : Subgroup E} {p : ℕ} [Finite E] [IsAlgClosed k]
    (d : CoprimeWeight G A K P χ p)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ)
    (min : SmallerSections k A K p)

local notation "H" => G ⊓ normalizer (P : Set E)

include d fail min

/-- Both tests pass from an orthogonal summand and its complement
to the whole section. -/
theorem exponent_and_fixed :
    ∀ x ∈ K, x^2 ∈ A ∧ (x ∈ H → x ∈ A) := by
  classical
  let Good (D : Subgroup E) := ∀ x ∈ D, x^2 ∈ A ∧ (x ∈ H → x ∈ A)
  by_contra bad
  obtain ⟨D, ⟨ad, dk, nd, no⟩, least⟩ :=
    (Set.toFinite {D : Subgroup E | A ≤ D ∧ D ≤ K ∧ G ≤ normalizer (D : Set E) ∧
      ¬ Good D}).exists_minimal ⟨K, d.ak, le_rfl, d.normal, bad⟩
  have lt : A < D := lt_of_le_not_ge ad (fun da =>
    no (fun x hx => ⟨A.pow_mem (da hx) _, fun _ => da hx⟩))
  have nil := d.nil
  obtain ⟨B, ab, bd, nb, kb, minimal⟩ :=
    exists_central_chief_section_le lt dk nd d.kg d.weight.normal d.normal
  have bk := bd.trans dk
  obtain ⟨full, moved, exp⟩ := d.minimal_chief fail min ab bk nb kb minimal
  obtain ⟨C, ck, nc, bc, join, _⟩ := d.weight.exists_orthogonal ab.le bk d.kg nb d.normal kb full
  have good : Good (D ⊓ C) := by
    by_contra ne
    have le : D ≤ D ⊓ C := least
      ⟨le_inf ad (bc.ge.trans inf_le_right), inf_le_left.trans dk,
        (le_inf nd nc).trans inf_normalizer_le_normalizer_inf, ne⟩ inf_le_left
    exact ab.not_ge ((le_inf le_rfl (bd.trans (le.trans inf_le_right))).trans bc.le)
  apply no
  intro x hx
  have mem : x ∈ (↑(B ⊔ C) : Set E) := by rw [join]; exact dk hx
  rw [coe_mul_of_right_le_normalizer_left B C (ck.trans (d.kg.trans nb))] at mem
  obtain ⟨b, hb, c, hc, rfl⟩ := mem
  obtain ⟨sqc, fixc⟩ := good c ⟨(D.mul_mem_cancel_left (bd hb)).mp hx, hc⟩
  constructor
  · have cb := kb (commutator_mem_commutator (ck hc) hb)
    have eq : (b*c)^2 = conj b ⁅c,b⁆ * b^2 * c^2 := by
      rw [conj_apply, commutatorElement_def]
      simp only [sq]
      group
    rw [eq]
    exact A.mul_mem (A.mul_mem (d.weight.conj_mem (d.kg (bk hb)) cb) (exp b hb)) sqc
  · intro hit
    let U := G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)
    have cu : c ∈ U := OrthogonalNormalizer.left_le (ck.trans d.kg) hc
    have bu : b ∈ U := (U.mul_mem_cancel_right cu).mp
      (OrthogonalNormalizer.normalizer_le nc hit)
    have ba : b ∈ A := (OrthogonalNormalizer.inf_eq_of_moved bk ck d.pg nb nc d.inter bc moved).le
      ⟨hb, bu⟩
    have bh : b ∈ H := ⟨d.weight.le ba, le_normalizer (d.ap ba)⟩
    exact A.mul_mem ba (fixc (((H).mul_mem_cancel_left bh).mp hit))

/-- The elementary abelian section has no radical for the commutator
pairing. -/
theorem elementary_full :
    ⁅K,K⁆ ≤ A ∧ NoRegularCosets K A χ ∧ K ⊓ (H) = A ∧
      (∀ x ∈ K, x ^ 2 ∈ A) ∧ ∃ n : ℕ, A.relIndex K = 2 ^ (2*n) := by
  have test := d.exponent_and_fixed fail min
  have exp : ∀ x ∈ K, x ^ 2 ∈ A := fun x hx => (test x hx).1
  have comm : ⁅K,K⁆ ≤ A := by
    apply commutator_le.mpr
    intro x hx y hy
    have eq : ⁅x,y⁆ = (x*y)^2 * conj y⁻¹ (x^2)⁻¹ * (y^2)⁻¹ := by
      rw [commutatorElement_def, conj_apply]
      simp only [sq]
      group
    rw [eq]
    exact A.mul_mem (A.mul_mem (exp _ (K.mul_mem hx hy))
      (d.weight.conj_mem (G.inv_mem (d.kg hy)) (A.inv_mem (exp _ hx)))) (A.inv_mem (exp _ hy))
  have full := d.weight.full_of_minimal d.ak d.kg d.normal comm
    (fun B ab bk nb m => (d.minimal_chief fail min ab bk nb
      ((commutator_mono_right bk).trans comm) m).1)
  have order : (Nat.card K : k) ≠ 0 := by
    obtain ⟨m, eq⟩ := card_dvd_of_le d.kg
    intro z
    apply d.order
    rw [eq, Nat.cast_mul, z, zero_mul]
  have sq := full.isSquare (d.weight.restrict d.ak d.kg) order
  exact ⟨comm, full, le_antisymm (fun x hx => (test x hx.1).2 hx.2)
    (le_inf d.ak (le_inf d.weight.le (d.ap.trans le_normalizer))), exp,
    d.weight.relIndex_even_pow_of_exponent d.ak d.kg Nat.prime_two exp sq⟩

end CoprimeWeight
end CatLib.ProjectiveRep
