/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:43:38 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.OddOrthogonal
public import CatLib.RepresentationTheory.Projective.WeightComplement
public import CatLib.RepresentationTheory.Projective.ScalarDescent

/-! # Descent through a fully ramified central section

The orthogonal complement of B/A in K/A gives a smaller nilpotent
quotient. Its normalizer problem has exactly the same target subgroup.
If P fixes the section, the ambient group stays unchanged. If P moves
it and the section has odd order, the paired norm preserves the required
commutator criterion on the smaller ambient group.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace CoprimeWeight
open OrthogonalNormalizer

variable [Finite E] {p : ℕ} {K P C : Subgroup E} (d : CoprimeWeight G A K P χ p)

include d

/-- A proper normal factor C containing A gives a smaller failure if
the weight is fully ramified in the normalizer of CP. -/
theorem smaller_complement (ac : A ≤ C) (ck : C < K) (nc : G ≤ normalizer (C : Set E))
    (h : NoRegularCosets (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) A χ)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ D : Subgroup E, CoprimeWeight D A C P χ p ∧ A.relIndex C < A.relIndex K ∧
      ¬ NoRegularCosets (D ⊓ normalizer (P : Set E)) A χ := by
  let U := G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)
  have cu : C ≤ U := left_le (ck.le.trans d.kg)
  have inter : C ⊓ P = A :=
    le_antisymm ((inf_le_inf_right _ ck.le).trans d.inter.le) (le_inf ac d.ap)
  have order : (Nat.card U : k) ≠ 0 := by
    obtain ⟨m, eq⟩ := card_dvd_of_le (show U ≤ G from inf_le_left)
    intro z
    apply d.order
    rw [eq, Nat.cast_mul, z, zero_mul]
  have nil := d.nil
  have small : Group.IsNilpotent C :=
    isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique
      ((lowerCentralSeries_mono (Group.nilpotencyClass K) ck.le).trans
        (lowerCentralSeries_eq_bot_of_nilpotencyClass_le (S := K) le_rfl).le))
  have size := relIndex_mul_relIndex A C K ac ck.le
  have cop : ¬ p ∣ A.relIndex C := fun div =>
    d.coprime (size ▸ dvd_mul_of_dvd_left div _)
  refine ⟨U, ⟨d.weight.restrict (ac.trans cu) inf_le_left, h, order, d.prime, small, cu,
    right_le d.pg, inf_le_left.trans nc, inf_le_right, inter, d.power, cop⟩, ?_, ?_⟩
  · rw [← size]
    exact lt_mul_of_one_lt_right (Nat.card_pos (α := C ⧸ A.subgroupOf C))
      (lt_of_le_of_ne (Nat.card_pos (α := K ⧸ C.subgroupOf K))
        (fun eq => ck.not_ge (relIndex_eq_one.mp eq.symm)))
  · have eq : U ⊓ normalizer (P : Set E) = G ⊓ normalizer (P : Set E) :=
      le_antisymm (inf_le_inf_right _ inf_le_left) (le_inf (normalizer_le nc) inf_le_right)
    rwa [eq]

/-- A fully ramified central section can be removed whenever P fixes
it or its order is odd. -/
theorem orthogonal_descent (lt : A < B) (bk : B ≤ K)
    (nb : G ≤ normalizer (B : Set E)) (cent : ⁅K,B⁆ ≤ A) (full : NoRegularCosets B A χ)
    (branch : B ≤ G ⊓ normalizer (P : Set E) ∨
      B ⊓ (G ⊓ normalizer (P : Set E)) = A ∧ ¬ 2 ∣ A.relIndex B)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ D C : Subgroup E, C ≤ K ∧ CoprimeWeight D A C P χ p ∧
      A.relIndex C < A.relIndex K ∧ ¬ NoRegularCosets (D ⊓ normalizer (P : Set E)) A χ := by
  have : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  obtain ⟨C, ck, nc, bc, join, orth⟩ :=
    d.weight.exists_orthogonal lt.le bk d.kg nb d.normal cent full
  have ac := bc.ge.trans inf_le_right
  have proper : C < K := lt_of_le_not_ge ck (fun kc =>
    lt.not_ge ((le_inf le_rfl (bk.trans kc)).trans bc.le))
  have h : NoRegularCosets (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) A χ := by
    rcases branch with fixed | ⟨moved, odd⟩
    · rw [eq_of_fixed d.kg d.pg d.weight.normal nc d.normal d.product
        d.inter join pp d.coprime fixed]
      exact d.ramified
    · exact d.odd_orthogonal_descent lt.le bk nb cent ck nc orth moved odd bc join
  obtain ⟨D, e, smaller, bad⟩ := d.smaller_complement ac proper nc h fail
  exact ⟨D, C, ck, e, smaller, bad⟩

end CoprimeWeight
end CatLib.ProjectiveRep
