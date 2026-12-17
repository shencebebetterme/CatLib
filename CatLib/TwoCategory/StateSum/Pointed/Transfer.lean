/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:19:30 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Boundary
public import Mathlib.Data.Matrix.Mul

/-! # Transfer matrices of pointed state sums

Rows record incoming edge colours, columns record outgoing colours.
Composition sums over all colours on the common oriented edges. The
matrix product follows by sewing actual agreeing colourings. These
identities apply equally to overlapping chains and to a gluing with no
shared vertices.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Transfer
open Pointed.Pentagon
open scoped Classical
variable {V G k I J : Type*} [Group G] [Field k]

/-- Every observed edge occurs in the indicated chain. -/
def Supported (C : Chain V) (p : I → V × V) : Prop := ∀ i, Edge C (p i).1 (p i).2

variable [Fintype V] [Fintype G] (M : Model G kˣ)

/-- Sum over the ordinary fields extending the two fixed boundary colours. -/
def matrix (C : Chain V) (p : I → V × V) (q : J → V × V) :
    Matrix (I → G) (J → G) k := fun a b =>
  ∑ f : Ordinary C G, if observe p f.val.val = a ∧ observe q f.val.val = b then
    (amplitude M C f.val.val).val else 0

/-- Summing two compatible boundary wavefunctions over the seam counts
each agreeing pair of fields exactly once. The functions `u` and `v`
allow arbitrary insertions on either side. -/
theorem contract {C D : Chain V} (u : Ordinary C G → k) (v : Ordinary D G → k) :
    (∑ s : Shared C D → G,
      (∑ f : Ordinary C G, if observe (seam C D) f.val.val = s then u f else 0) *
      (∑ g : Ordinary D G, if observe (seam C D) g.val.val = s then v g else 0)) =
    ∑ x : Pairs C D G, u x.val.1 * v x.val.2 := by
  let P (x : Ordinary C G × Ordinary D G) := Agree x.1 x.2
  let T := Finset.univ.filter P
  let w (x : Ordinary C G × Ordinary D G) := u x.1 * v x.2
  have step : ∑ x ∈ T, w x = ∑ x : Pairs C D G, w x.val :=
    Finset.sum_subtype T (by intro x; simp [T,P]) w
  refine Eq.trans ?_ step
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [mul_ite, mul_zero]
  have e : observe (seam C D) g.val.val = observe (seam C D) f.val.val ↔ Agree f g :=
    eq_comm.trans (matching f g)
  simp only [e, w]

/-- Sew along every common edge. The result is ordinary matrix multiplication,
including the cases of repeated outer observations and empty interfaces. -/
theorem matrix_append {C D : Chain V} {p : I → V × V} {q : J → V × V}
    (hp : Supported C p) (hq : Supported D q) :
    matrix M (C ++ D) p q = matrix M C p (seam C D) * matrix M D (seam C D) q := by
  ext a b
  let u (f : Ordinary C G) := if observe p f.val.val = a then (amplitude M C f.val.val).val else 0
  let v (g : Ordinary D G) := if observe q g.val.val = b then (amplitude M D g.val.val).val else 0
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ ((contract u v).symm.trans ?_)
  · symm
    apply Fintype.sum_equiv sewing
    intro x
    let f := x.val.1
    let g := x.val.2
    have l : observe p (join f g) = observe p f.val.val :=
      funext fun i => join_left f g _ _ (hp i)
    have r : observe q (join f g) = observe q g.val.val :=
      funext fun i => x.property.join_right _ _ (hq i)
    change u f * v g = if observe p (join f g) = a ∧ observe q (join f g) = b then
      (amplitude M (C ++ D) (join f g)).val else 0
    rw [l,r,amplitude_append,amplitude_congr M (join_left f g),
      amplitude_congr M x.property.join_right,Units.val_mul]
    simp only [u,v]
    split_ifs <;> simp_all only [and_self,not_true_eq_false,zero_mul,mul_zero]
    tauto
  · apply Finset.sum_congr rfl
    intro s _
    unfold matrix
    congr 1
    · apply Finset.sum_congr rfl
      intro f _
      by_cases h : observe (seam C D) f.val.val = s <;> simp [u,h]
    · apply Finset.sum_congr rfl
      intro g _
      by_cases h : observe (seam C D) g.val.val = s <;> simp [v,h]

/-- Vertices incident with at least one specified boundary edge. -/
abbrev Vertices (p : I → V × V) := {x : V // ∃ i, (p i).1 = x ∨ (p i).2 = x}

omit [Fintype V] in
theorem seam_incident (C D : Chain V) (x : V) :
    (∃ i, (seam C D i).1 = x ∨ (seam C D i).2 = x) ↔ Edge C x x ∧ Edge D x x := by
  constructor
  · rintro ⟨i,h|h⟩
    · rw [← h]
      exact ⟨i.property.1.left,i.property.2.left⟩
    · rw [← h]
      exact ⟨i.property.1.symm.left,i.property.2.symm.left⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨(x,x),a,b⟩, .inl rfl⟩

/-- The shared diagonal edges detect exactly the doubly counted vertices. -/
theorem card_active (C D : Chain V) :
    Fintype.card (Active (C ++ D)) + Fintype.card (Vertices (seam C D)) =
      Fintype.card (Active C) + Fintype.card (Active D) := by
  unfold Active Vertices
  simp only [Fintype.card_subtype, edge_append, seam_incident, Finset.filter_or,
    Finset.filter_and, Finset.card_union_add_card_inter]

/-- Divide the raw matrix by the order of the full active vertex gauge group. -/
def gauge (C : Chain V) (p : I → V × V) (q : J → V × V) : Matrix (I → G) (J → G) k :=
  ((Fintype.card G : k) ^ Fintype.card (Active C))⁻¹ • matrix M C p q

/-- Normalize away from the incoming boundary. The seam charge is then
paid exactly once in a composite. -/
def relative (C : Chain V) (p : I → V × V) (q : J → V × V) : Matrix (I → G) (J → G) k :=
  (Fintype.card G : k) ^ Fintype.card (Vertices p) • gauge M C p q

variable [CharZero k]

/-- Gauge-normalized matrices compose with one correction factor `|G|` per
shared vertex, regardless of the number of edges meeting there. -/
theorem gauge_append {C D : Chain V} {p : I → V × V} {q : J → V × V}
    (hp : Supported C p) (hq : Supported D q) :
    gauge M (C ++ D) p q = (Fintype.card G : k) ^ Fintype.card (Vertices (seam C D)) •
      (gauge M C p (seam C D) * gauge M D (seam C D) q) := by
  unfold gauge
  rw [matrix_append M hp hq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  have nz : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [mul_assoc, ← mul_inv, ← pow_add, ← card_active, pow_add, mul_inv, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ nz), mul_one]

/-- With the incoming convention normalized gluing is strict matrix composition. -/
theorem relative_append {C D : Chain V} {p : I → V × V} {q : J → V × V}
    (hp : Supported C p) (hq : Supported D q) :
    relative M (C ++ D) p q =
      relative M C p (seam C D) * relative M D (seam C D) q := by
  unfold relative
  rw [gauge_append M hp hq, Matrix.smul_mul, Matrix.mul_smul]
  congr 4
  all_goals exact Subsingleton.elim _ _

omit [Fintype V] [Fintype G] [Group G] in
theorem Supported.observe_eq {C : Chain V} {p : I → V × V} (hp : Supported C p)
    {f g : FieldData V G} (h : ∀ x y, Edge C x y → f x y = g x y) :
    observe p f = observe p g := funext fun i => h _ _ (hp i)

/-- A fixed entry of the normalized matrix equals insertion of the two
boundary projectors, even when some vertices are unused. -/
theorem gauge_apply {C : Chain V} {p : I → V × V} {q : J → V × V}
    (hp : Supported C p) (hq : Supported C q) (a : I → G) (b : J → G) :
    gauge M C p q a b =
      insertion M C (fun t => if observe p t = a ∧ observe q t = b then 1 else 0) := by
  let F (t : FieldData V G) : k :=
    if observe p t = a ∧ observe q t = b then (amplitude M C t).val else 0
  have e (f g : FieldData V G) (h : ∀ x y, Edge C x y → f x y = g x y) : F f = F g := by
    unfold F
    rw [hp.observe_eq h, hq.observe_eq h, amplitude_congr M h]
  unfold insertion
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_separate C F e]
  have eq : Fintype.card V = Fintype.card (Active C) + Fintype.card (Spare C) := by
    unfold Active Spare
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
  have nz : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [eq, pow_add, ← mul_assoc, mul_inv, mul_assoc (_⁻¹) (_⁻¹),
    inv_mul_cancel₀ (pow_ne_zero _ nz), mul_one]
  rfl

omit [Fintype V] in
theorem Supported.patch {O : Chain V} {u : Fin 6 → V} {p : I → V × V}
    (hp : Supported O p) (R : Patch O u) : Supported R.region p :=
  fun i => (edge_append _ _ _ _).mpr (.inl (hp i))

/-- The normalized transfer matrix is unchanged under an ordered
Pachner replacement supported away from the observed boundary. -/
theorem relative_move {O : Chain V} {u : Fin 6 → V} (P Q : Patch O u)
    (s : Q.side = P.sideᶜ) (z : Q.pos = !P.pos) {p : I → V × V} {q : J → V × V}
    (hp : Supported O p) (hq : Supported O q) :
    relative M P.region p q = relative M Q.region p q := by
  unfold relative
  congr 1
  ext a b
  refine (gauge_apply M (hp.patch P) (hq.patch P) a b).trans (Eq.trans ?_ (gauge_apply M (hp.patch Q) (hq.patch Q) a b).symm)
  apply insertion_move M P Q s z
  intro f g e
  rw [hp.observe_eq e, hq.observe_eq e]

/-- With empty incoming and outgoing boundaries, the single entry of the
relative transfer matrix is precisely the normalized partition function. -/
theorem relative_empty (C : Chain V) :
    relative M C (Empty.elim : Empty → V × V) Empty.elim Empty.elim Empty.elim = Z M C := by
  rw [normalization]
  simp [relative, gauge, Vertices, matrix]
  apply Finset.sum_congr rfl
  intro g _
  exact ite_eq_left (funext fun i => i.elim)

end CatLib.TwoCategory.StateSum.Transfer
