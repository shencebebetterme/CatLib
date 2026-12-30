/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:19:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimension

/-! # Adding a root string to an independent family

The criterion only tests products up to the order being extracted. It can
therefore be used without any straightening formula at larger orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false

variable {k A ι β : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}

/-- Left multiplication preserves the contraction up to a unit. -/
def SlidesLeft (T : A →ₗ[k] A) (z : A) : Prop :=
  ∃ c : kˣ, ∀ u : A, T (z*u) = (c : k) • (z * T u)

/-- Right multiplication preserves the contraction up to a unit. -/
def SlidesRight (T : A →ₗ[k] A) (z : A) : Prop :=
  ∃ c : kˣ, ∀ u : A, T (u*z) = (c : k) • (T u * z)

variable {T : A →ₗ[k] A} {z y : A}

theorem SlidesLeft.one : SlidesLeft T 1 :=
  ⟨1, fun u => by simp⟩

theorem SlidesRight.one : SlidesRight T 1 :=
  ⟨1, fun u => by simp⟩

theorem SlidesLeft.mul (hz : SlidesLeft T z) (hy : SlidesLeft T y) : SlidesLeft T (z*y) := by
  obtain ⟨c,hc⟩ := hz
  obtain ⟨d,hd⟩ := hy
  exact ⟨c*d,fun u => by rw [mul_assoc, hc, hd, mul_smul_comm, smul_smul, Units.val_mul, mul_assoc]⟩

theorem SlidesRight.mul (hz : SlidesRight T z) (hy : SlidesRight T y) : SlidesRight T (z*y) := by
  obtain ⟨c,hc⟩ := hz
  obtain ⟨d,hd⟩ := hy
  exact ⟨d*c,fun u => by rw [← mul_assoc, hd, hc, smul_mul_assoc, smul_smul,
    Units.val_mul, mul_assoc]⟩

theorem SlidesRight.inverse (hz : SlidesRight T z) (hy : y*z = 1) (hz' : z*y = 1) :
    SlidesRight T y := by
  obtain ⟨c,hc⟩ := hz
  refine ⟨c⁻¹,fun u => ?_⟩
  have h := hc (u*y)
  rw [mul_assoc, hy, mul_one] at h
  rw [h, smul_mul_assoc, mul_assoc, hz', mul_one, smul_smul, Units.inv_mul, one_smul]

theorem SlidesLeft.pow (hz : SlidesLeft T z) (b : ℕ) : SlidesLeft T (z^b) := by
  induction b with
  | zero => rw [pow_zero]; exact .one
  | succ b ih => rw [pow_succ]; exact ih.mul hz

theorem SlidesRight.pow (hz : SlidesRight T z) (b : ℕ) : SlidesRight T (z^b) := by
  induction b with
  | zero => rw [pow_zero]; exact .one
  | succ b ih => rw [pow_succ]; exact ih.mul hz

/-- A product of bounded powers in a prescribed order. -/
def orderedPowers (X : ι → A) (w : List ι) (a : Fin w.length → Fin n) : A :=
  (List.ofFn fun j : Fin w.length => X (w.get j) ^ (a j).val).prod

/-- A product of bounded powers in the opposite order. -/
def reversePowers (X : ι → A) (w : List ι) (a : Fin w.length → Fin n) : A :=
  (List.ofFn fun j : Fin w.length => X (w.get j) ^ (a j).val).reverse.prod

theorem orderedPowers_cons (X : ι → A) (i : ι) (w : List ι) (a : Fin (i::w).length → Fin n) :
    orderedPowers X (i::w) a = X i ^ (a 0).val * orderedPowers X w (fun j => a j.succ) := by
  simp only [orderedPowers,List.length_cons,List.ofFn_succ,List.prod_cons,List.get_cons_zero]
  rfl

theorem reversePowers_cons (X : ι → A) (i : ι) (w : List ι) (a : Fin (i::w).length → Fin n) :
    reversePowers X (i::w) a = reversePowers X w (fun j => a j.succ) * X i ^ (a 0).val := by
  simp only [reversePowers,List.length_cons,List.ofFn_succ,List.reverse_cons,
    List.prod_append,List.prod_singleton,List.get_cons_zero]
  rfl

theorem SlidesLeft.reversePowers {X : ι → A} (w : List ι)
    (h : ∀ j ∈ w, SlidesLeft T (X j)) (a : Fin w.length → Fin n) :
    SlidesLeft T (Lusztig.reversePowers X w a) := by
  induction w with
  | nil => simpa [Lusztig.reversePowers] using (one (T := T))
  | cons i w ih =>
    rw [reversePowers_cons]
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _).mul
      ((h i List.mem_cons_self).pow _)

theorem SlidesRight.orderedPowers {X : ι → A} (w : List ι)
    (h : ∀ j ∈ w, SlidesRight T (X j)) (a : Fin w.length → Fin n) :
    SlidesRight T (Lusztig.orderedPowers X w a) := by
  induction w with
  | nil => simpa [Lusztig.orderedPowers] using (one (T := T))
  | cons i w ih =>
    rw [orderedPowers_cons]
    exact ((h i List.mem_cons_self).pow _).mul
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _)

/-- A triangular family of contractions proves independence of the inserted powers. -/
theorem independent_insert_powers [Fintype β] (x : A) (l r : β → A)
    (h : LinearIndependent k (fun b => l b * r b))
    (extract : ∀ i : Fin n, ∃ (φ : A →ₗ[k] A) (c : kˣ),
      (∀ j : Fin n, j ≤ i → φ (x ^ j.val) = if j = i then (c : k) • (1 : A) else 0) ∧
      (∀ b, SlidesLeft φ (l b)) ∧ (∀ b, SlidesRight φ (r b))) :
    LinearIndependent k (fun p : Fin n × β => l p.2 * x ^ p.1.val * r p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  by_contra hp
  let s := Finset.univ.filter fun z => g z ≠ 0
  obtain ⟨⟨i,b⟩,hi,hmax⟩ := Finset.exists_max_image s Prod.fst
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨φ,c,hc,hl,hr⟩ := extract i
  choose d hd using hl
  choose e he using hr
  have eq := congrArg φ hg
  rw [map_zero, Fintype.sum_prod_type, map_sum, Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _)] at eq
  · simp only [map_sum, map_smul, he, hd, hc i le_rfl, ite_eq_left, mul_smul_comm,
      mul_one, smul_mul_assoc, smul_smul] at eq
    have zero := Fintype.linearIndependent_iff.mp h _ eq b
    exact (Finset.mem_filter.mp hi).2 ((mul_eq_zero.mp zero).resolve_right
      (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))))
  · intro j _ hji
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases e : g (j,b) = 0
    · rw [e, zero_smul, map_zero]
    have le : j ≤ i := hmax (j,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
    rw [map_smul, he, hd, hc j le, ite_eq_right hji, mul_zero, smul_zero,
      zero_mul, smul_zero, smul_zero]

end CatLib.QuantumGroup.Lusztig
