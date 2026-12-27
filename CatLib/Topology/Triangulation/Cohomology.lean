/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R580.
-/
module

public import CatLib.Topology.Triangulation.Simplex
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.Fin.Parity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Multiplicative simplicial cohomology and orientation pairing -/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {A : Type*} [CommGroup A]

variable {d : ℕ} in
/-- The vertices of the `i`-th face of a simplex are the vertices of the simplex other than the
`i`-th one, in the same order. -/
theorem Simplex.face_vertex (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (s.face i).vertex j = s.vertex (i.succAbove j) := by
  have h := Finset.orderEmbOfFin_unique (s := (s.face i).1) (s.face i).2.2
    (f := fun j => s.vertex (i.succAbove j))
    (fun x => Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne i x (s.vertex.injective h),
      Finset.orderEmbOfFin_mem _ _ _⟩)
    (fun a b hab => s.vertex.strictMono (Fin.strictMono_succAbove i hab))
  exact (congrFun h j).symm

private theorem zpow_sum_eq {ι : Type*} (a : A) (s : Finset ι) (e : ι → ℤ) :
    a ^ (∑ i ∈ s, e i) = ∏ i ∈ s, a ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

/-- A multiplicative coboundary pairs trivially with the oriented fundamental cycle. -/
theorem Orientation.prod_boundary {d : ℕ} (o : T.Orientation (d + 1))
    (f : T.Simplex d → A) :
    (∏ s : T.Simplex (d + 1), (∏ i : Fin (d + 2), f (s.face i) ^ ((-1 : ℤ) ^ i.val)) ^
      (o.sign s : ℤ)) = 1 := by
  classical
  let n := fun (s : T.Simplex (d + 1)) (i : Fin (d + 2)) => (-1 : ℤ) ^ i.val * (o.sign s : ℤ)
  have h : (∏ t : T.Simplex d, ∏ s : T.Simplex (d + 1), ∏ i : Fin (d + 2),
      f t ^ (if s.face i = t then n s i else 0)) = 1 := by
    refine Finset.prod_eq_one fun t _ => ?_
    simp only [← zpow_sum_eq]
    have ht := o.boundary_eq_zero t.val t.property.1
    rw [finsum_eq_sum_of_fintype] at ht
    simp only [Subtype.ext_iff, Simplex.face, n]
    rw [ht, zpow_zero]
  rw [Finset.prod_comm] at h
  rw [← h]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.prod_comm (s := Finset.univ (α := T.Simplex d)), ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [n, zpow_mul]

/-- Ordered simplicial cochain differential with multiplicative coefficients. -/
def coboundary (T : TriangulationB X) (A : Type*) [CommGroup A] (d : ℕ) :
    (T.Simplex d → A) →* (T.Simplex (d + 1) → A) where
  toFun f s := ∏ i : Fin (d + 2), f (s.face i) ^ ((-1 : ℤ) ^ i.val)
  map_one' := by ext; simp
  map_mul' := by intro f g; ext; simp [mul_zpow, Finset.prod_mul_distrib]

/-- Deleting two different vertices in either order gives the same face. -/
theorem Simplex.face_face {d : ℕ} (s : T.Simplex (d + 2)) (i : Fin (d + 3)) (j : Fin (d + 2)) :
    (s.face (i.succAbove j)).face (j.predAbove i) = (s.face i).face j := by
  apply Subtype.ext
  change (s.1.erase _).erase ((s.face _).vertex _) = (s.1.erase _).erase ((s.face _).vertex _)
  rw [face_vertex, face_vertex, Fin.succAbove_succAbove_predAbove, Finset.erase_right_comm]

/-- Every codimension-two face occurs twice with opposite signs. -/
theorem coboundary_coboundary {d : ℕ} (f : T.Simplex d → A) :
    T.coboundary A (d + 1) (T.coboundary A d f) = 1 := by
  funext s
  let F := fun (i : Fin (d + 3)) (j : Fin (d + 2)) =>
    f ((s.face i).face j) ^ ((-1 : ℤ) ^ (i.val + j.val))
  change (∏ i : Fin (d + 3), (∏ j : Fin (d + 2), f ((s.face i).face j) ^
    ((-1 : ℤ) ^ j.val)) ^ ((-1 : ℤ) ^ i.val)) = 1
  have h : (∏ i, ∏ j, F i j) = 1 := by
    rw [← Fintype.prod_prod_type']
    refine Finset.prod_involution (fun z _ => (z.1.succAbove z.2, z.2.predAbove z.1))
      ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · rintro ⟨i, j⟩ _
      dsimp [F]
      rw [Simplex.face_face, Fin.neg_one_pow_succAbove_add_predAbove, zpow_neg, mul_inv_cancel]
    · rintro ⟨i, j⟩ _ _ he
      exact Fin.succAbove_ne i j (congrArg Prod.fst he)
    · rintro ⟨i, j⟩ _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp [F]
  rw [← zpow_mul, ← pow_add, Nat.add_comm j.val i.val]

/-- Ordered simplicial cohomology in degree three. -/
abbrev ThirdCohomology (T : TriangulationB X) (A : Type*) [CommGroup A] :=
  (T.coboundary A 3).ker ⧸
    ((T.coboundary A 2).range.comap (T.coboundary A 3).ker.subtype)

/-- Evaluation of a cohomology class on the oriented cycle. -/
noncomputable def Orientation.evaluate (o : T.Orientation 3) : T.ThirdCohomology A →* A :=
  QuotientGroup.lift _
    { toFun := fun f => ∏ s : T.Simplex 3, f.val s ^ (o.sign s : ℤ)
      map_one' := by simp
      map_mul' := by intro f g; simp [mul_zpow, Finset.prod_mul_distrib] }
    (by
      intro f hf
      obtain ⟨g, hg⟩ := hf
      change (∏ s : T.Simplex 3, f.val s ^ (o.sign s : ℤ)) = 1
      change T.coboundary A 2 g = f.val at hg
      rw [← hg]
      exact o.prod_boundary g)

end TriangulationB
