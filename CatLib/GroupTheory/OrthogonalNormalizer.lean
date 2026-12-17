/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:41:00 +08:00
-/
module

public import CatLib.GroupTheory.CoprimeInertia
public import CatLib.GroupTheory.RelativeFrattini
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Normalizers for a decomposition of a normal section

In the fully ramified case of the Howlett–Isaacs reduction, K/A is the
product of B/A and its orthogonal complement C/A. The group theory here
uses only the product and intersection conditions. Inside G, write H
for the normalizer of P and U for the normalizer of CP. Frattini's
argument gives U = CH and G = BU. The two normalizers cut out the
same subgroup of B.
-/

public section

namespace CatLib.OrthogonalNormalizer

open Subgroup

variable {E : Type*} [Group E] {A B C K P G : Subgroup E}

/-- Inside G, normalizing P suffices to normalize CP. -/
theorem normalizer_le (nc : G ≤ normalizer (C : Set E)) :
    G ⊓ normalizer (P : Set E) ≤ G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E) :=
  le_inf inf_le_left ((le_inf (inf_le_left.trans nc) inf_le_right).trans
    (inf_normalizer_le_normalizer_sup C P))

/-- The left factor lies in the relative normalizer of CP. -/
theorem left_le (cg : C ≤ G) :
    C ≤ G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E) :=
  le_inf cg (le_sup_left.trans le_normalizer)

/-- The right factor lies in the relative normalizer of CP. -/
theorem right_le (pg : P ≤ G) :
    P ≤ G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E) :=
  le_inf pg (le_sup_right.trans le_normalizer)

/-- A commutator of an element of B normalizing CP with an element
of P belongs to B and to CP, hence to A. Thus this element of B
already normalizes P. -/
theorem inf_eq (bk : B ≤ K) (ck : C ≤ K) (pg : P ≤ G) (nb : G ≤ normalizer (B : Set E))
    (nc : G ≤ normalizer (C : Set E)) (kp : K ⊓ P = A) (bc : B ⊓ C = A) :
    B ⊓ (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) =
      B ⊓ (G ⊓ normalizer (P : Set E)) := by
  have ac : A ≤ C := bc.ge.trans inf_le_right
  have cut : K ⊓ (C ⊔ P) = C := by
    simpa only [inf_assoc, inf_idem] using
      CoprimeInertia.intersection ac ck le_rfl (pg.trans nc) kp
  let D := B ⊓ (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E))
  have db : ⁅D, P⁆ ≤ B :=
    (commutator_mono_left inf_le_left).trans
      (le_normalizer_iff_commutator_le_left.mp (pg.trans nb))
  have dcp : ⁅D, P⁆ ≤ C ⊔ P := (commutator_mono_right le_sup_right).trans
    (le_normalizer_iff_commutator_le_right.mp (inf_le_right.trans inf_le_right))
  have dc : ⁅D, P⁆ ≤ C := (le_inf (db.trans bk) dcp).trans cut.le
  have dp : ⁅D, P⁆ ≤ P := (le_inf db dc).trans (bc.le.trans (kp.ge.trans inf_le_right))
  exact le_antisymm (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
    (le_normalizer_iff_commutator_le_right.mpr dp))) (inf_le_inf_left B (normalizer_le nc))

/-- In the moved case, U intersects B in the base of the section. -/
theorem inf_eq_of_moved (bk : B ≤ K) (ck : C ≤ K) (pg : P ≤ G) (nb : G ≤ normalizer (B : Set E))
    (nc : G ≤ normalizer (C : Set E)) (kp : K ⊓ P = A) (bc : B ⊓ C = A)
    (moved : B ⊓ (G ⊓ normalizer (P : Set E)) = A) :
    B ⊓ (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) = A :=
  (inf_eq bk ck pg nb nc kp bc).trans moved

variable [Finite E] {p n : ℕ} [Fact p.Prime]

/-- Relative Frattini applied to CP, using the index of P in KP. -/
theorem eq_sup (ck : C ≤ K) (kg : K ≤ G) (pg : P ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nc : G ≤ normalizer (C : Set E))
    (nk : G ≤ normalizer (K : Set E)) (kp : K ⊓ P = A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E) = C ⊔ (G ⊓ normalizer (P : Set E)) := by
  have ap : A ≤ P := kp.ge.trans inf_le_right
  rw [← CoprimeInertia.relIndex_product pg nk kp] at cop
  simpa only [← inf_assoc, inf_idem] using relative_frattini_normalizer ap pp cop na
    le_rfl nc ck (sup_le (ck.trans kg) pg)

/-- Every element of U is a product of an element of C and one of H. -/
theorem factor_normalizer (ck : C ≤ K) (kg : K ≤ G) (pg : P ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nc : G ≤ normalizer (C : Set E))
    (nk : G ≤ normalizer (K : Set E)) (kp : K ⊓ P = A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    {u : E} (hu : u ∈ G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) :
    ∃ c ∈ C, ∃ h ∈ G ⊓ normalizer (P : Set E), c * h = u := by
  rw [eq_sup ck kg pg na nc nk kp pp cop] at hu
  change u ∈ (↑(C ⊔ (G ⊓ normalizer (P : Set E))) : Set E) at hu
  rw [coe_mul_of_right_le_normalizer_left _ _ (inf_le_left.trans nc)] at hu
  exact hu

/-- Frattini gives G = KH. Since K = BC, this is precisely G = BU. -/
theorem sup_eq (kg : K ≤ G) (pg : P ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nc : G ≤ normalizer (C : Set E))
    (nk : G ≤ normalizer (K : Set E))
    (nkp : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (kp : K ⊓ P = A) (join : B ⊔ C = K)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    B ⊔ (G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)) = G := by
  have ck : C ≤ K := le_sup_right.trans join.le
  rw [eq_sup ck kg pg na nc nk kp pp cop, ← sup_assoc, join,
    ← eq_sup le_rfl kg pg na nk nk kp pp cop, inf_of_le_left nkp]

/-- Every element of G is a product of an element of B and one of U. -/
theorem factor (kg : K ≤ G) (pg : P ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nb : G ≤ normalizer (B : Set E))
    (nc : G ≤ normalizer (C : Set E)) (nk : G ≤ normalizer (K : Set E))
    (nkp : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (kp : K ⊓ P = A) (join : B ⊔ C = K)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    {g : E} (hg : g ∈ G) :
    ∃ b ∈ B, ∃ u ∈ G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E), b * u = g := by
  let U := G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E)
  have mem : g ∈ (↑(B ⊔ U) : Set E) := (sup_eq kg pg na nc nk nkp kp join pp cop).ge hg
  rw [coe_mul_of_right_le_normalizer_left B U (inf_le_left.trans nb)] at mem
  exact mem

/-- In the fixed case B is already in H, so U is all of G. -/
theorem eq_of_fixed (kg : K ≤ G) (pg : P ≤ G)
    (na : G ≤ normalizer (A : Set E)) (nc : G ≤ normalizer (C : Set E))
    (nk : G ≤ normalizer (K : Set E))
    (nkp : G ≤ normalizer ((K ⊔ P : Subgroup E) : Set E))
    (kp : K ⊓ P = A) (join : B ⊔ C = K)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : B ≤ G ⊓ normalizer (P : Set E)) :
    G ⊓ normalizer ((C ⊔ P : Subgroup E) : Set E) = G := by
  have eq := sup_eq kg pg na nc nk nkp kp join pp cop
  rwa [sup_of_le_right (fixed.trans (normalizer_le nc))] at eq

end CatLib.OrthogonalNormalizer
