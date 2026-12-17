/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:10:33 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.OrbitBasis

/-! # Evaluation at a finite set of colors

The image consists precisely of equivariant matrices. The only missing
patterns are the ones with more blocks than colors. In particular the
specialization at every nonnegative integer fails to be faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical
variable (k : Type*) [Field k] (n : ℕ) {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The matrix from EGNO 9.12.1, extended by linearity. -/
def evaluate : Diagrams k A B →ₗ[k] Matrix (A → Fin n) (B → Fin n) k :=
  Finsupp.linearCombination k (matrix (Fin n) k)

omit [Fintype A] [Fintype B] in
@[simp] theorem evaluate_single (P : Setoid (A ⊕ B)) (a : k) :
    evaluate k n (Finsupp.single P a) = a • matrix (Fin n) k P :=
  Finsupp.linearCombination_single _ _ _

theorem evaluate_glue (f : Diagrams k A B) (g : Diagrams k B C) :
    evaluate k n (glue (n : k) f g) = evaluate k n f * evaluate k n g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => simp only [map_add, LinearMap.add_apply, i, j, Matrix.add_mul]
  | single P a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j => simp only [map_add, i, j, Matrix.mul_add]
    | single Q b =>
      rw [glue_single, evaluate_single, evaluate_single, evaluate_single,
        Matrix.smul_mul, Matrix.mul_smul, matrix_mul, Fintype.card_fin, smul_smul, smul_smul,
        mul_assoc]

theorem evaluate_id :
    evaluate k n (Finsupp.single (graph (Equiv.refl A)) 1) = 1 := by
  ext x y
  simp [matrix_graph, Matrix.one_apply]

omit [Fintype A] [Fintype B] in
theorem evaluate_apply (f : Diagrams k A B) (x : A → Fin n) (y : B → Fin n) :
    evaluate k n f x y = pattern k _ f (Setoid.ker (Sum.elim x y)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => simp [i, j]
  | single P a =>
    simp [pattern, Finsupp.linearCombination_single, matrix, respects_iff]

theorem evaluate_injective (large : Nat.card (A ⊕ B) ≤ n) :
    Function.Injective (evaluate k n (A := A) (B := B)) := by
  intro f g e
  apply pattern_injective k (A ⊕ B)
  funext P
  obtain ⟨x,y,rfl⟩ := realizes P large
  rw [← evaluate_apply, ← evaluate_apply, e]

/-- Equivariance under the diagonal action of the symmetric group. -/
def Invariant (M : Matrix (A → Fin n) (B → Fin n) k) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) x y, M (e ∘ x) (e ∘ y) = M x y

theorem evaluate_invariant (f : Diagrams k A B) : Invariant k n (evaluate k n f) := by
  intro e x y
  rw [evaluate_apply, evaluate_apply]
  apply congrArg (pattern k _ f)
  exact ((ker_eq_iff_perm (Sum.elim x y) (Sum.elim (e ∘ x) (e ∘ y))).mpr ⟨e, fun i => by cases i <;> rfl⟩).symm

theorem exists_evaluate (M : Matrix (A → Fin n) (B → Fin n) k) (h : Invariant k n M) :
    ∃ f : Diagrams k A B, evaluate k n f = M := by
  let color (p : (A → Fin n) × (B → Fin n)) := Setoid.ker (Sum.elim p.1 p.2)
  let values := Function.extend color (fun p => M p.1 p.2) 0
  have compat : ∀ p q, color p = color q → M p.1 p.2 = M q.1 q.2 := by
    rintro ⟨x, y⟩ ⟨u, v⟩ e
    obtain ⟨σ, r⟩ := (ker_eq_iff_perm _ _).mp e
    have left : σ ∘ x = u := funext fun i => r (.inl i)
    have right : σ ∘ y = v := funext fun i => r (.inr i)
    exact (h σ x y).symm.trans (by rw [left, right])
  refine ⟨(orbitEquiv k _).symm values, ?_⟩
  ext x y
  rw [evaluate_apply]
  change orbitEquiv k _ ((orbitEquiv k _).symm values) (color (x,y)) = M x y
  rw [LinearEquiv.apply_symm_apply]
  have fac : Function.FactorsThrough (fun p => M p.1 p.2) color := fun {p q} => compat p q
  exact fac.extend_apply 0 (x,y)

theorem orbit_killed_iff (P : Setoid (A ⊕ B)) :
    evaluate k n (orbit k P) = 0 ↔ n < Nat.card (Quotient P) := by
  constructor
  · intro zero
    by_contra! small
    let f := (Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Quotient P) ≤ Fintype.card (Fin n) by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using small)).some
    let g := f ∘ Quotient.mk P
    have eq : Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) = g := by funext i; cases i <;> rfl
    have ker : Setoid.ker g = P := Setoid.ext fun _ _ => f.injective.eq_iff.trans Quotient.eq
    have e := congrFun (congrFun zero (g ∘ Sum.inl)) (g ∘ Sum.inr)
    rw [evaluate_apply, eq, ker, pattern_orbit, Pi.single_eq_same] at e
    exact one_ne_zero e
  · intro large
    ext x y
    rw [evaluate_apply, pattern_orbit, Pi.single_eq_of_ne]
    · rfl
    · intro eq
      subst P
      let z := Sum.elim x y
      let f := Quotient.lift z (s := Setoid.ker z) (fun _ _ h => h)
      have inj : Function.Injective f := by
        intro i j
        induction i, j using Quotient.inductionOn₂
        exact fun h => Quotient.sound h
      have bound := Nat.card_le_card_of_injective f inj
      rw [Nat.card_fin] at bound
      exact large.not_ge bound

end CatLib.PartitionDiagram
