/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:40:04 +08:00
-/
import integrations.gln.TwistedTerms

/-! # Schur values from the reduced characteristic polynomial

The uniqueness argument is adapted from constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache 2.0, see LICENSES/gln),
Algebra/SymmetricFunctions/SchurExistence.lean. It works over a ring
with zero divisors provided the final elementary symmetric value is a unit.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands SymmetricFunctionAlgebra Polynomial Deformation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] {k : ℕ}

def PieriValues (e : ℕ → R) (s : (Fin k → ℤ) → R) : Prop :=
  s 0 = 1 ∧ (∀ a, ¬ Dom a → s a = 0) ∧
  ∀ a, Dom a → ∀ j, j ≤ k →
    ∑ I ∈ Finset.powersetCard j Finset.univ, s (a + fun i => if i ∈ I then 1 else 0) = e j * s a

private theorem pos {A : ℕ → R} {s s' : (Fin k → ℤ) → R} (h : PieriValues A s) (h' : PieriValues A s') (a : Lex (Fin k → ℕ)) :
    s (fun i => ofLex a i) = s' fun i => ofLex a i := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨a, rfl⟩ := toLex.surjective a
    simp only [ofLex_toLex]
    by_cases d : Dom fun i => (a i : ℤ)
    swap
    · rw [h.2.1 _ d, h'.2.1 _ d]
    by_cases z : a = 0
    · subst z; exact h.1.trans h'.1.symm
    have da : ∀ i j, i ≤ j → a j ≤ a i := fun i j l => Nat.cast_le.1 (d l)
    let J := Finset.univ.filter fun i => 0 < a i
    have key : ∀ I : Finset (Fin k), ¬ J ⊆ I → s ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ I then 1 else 0) =
        s' ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ I then 1 else 0) := fun I q => by
      obtain ⟨i, hi, mn⟩ := Finset.exists_min_image (J \ I) id (Finset.sdiff_nonempty.2 q)
      simp only [J, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, id] at hi mn
      have := ih (toLex fun i => a i - 1 + if i ∈ I then 1 else 0) ⟨i, fun l t => ?_, ?_⟩
      · convert this using 2 <;> ext <;> simp
      · have := da l i (le_of_lt t)
        have m : l ∈ I := by_contra fun u => (mn l ⟨by omega, u⟩).not_gt t
        change a l - 1 + _ = a l
        rw [ite_eq_left m]; omega
      · change a i - 1 + _ < a i
        rw [ite_eq_right hi.2]; omega
    have db : Dom fun i => ((a i - 1 : ℕ) : ℤ) := fun i j l => by have := da i j l; simp only; omega
    have k0 := key ∅ fun q => z (funext fun i => by simpa [J] using @q i)
    simp only [Finset.notMem_empty, ite_false, ← Pi.zero_def, add_zero] at k0
    have e := h.2.2 _ db J.card (by simpa using J.card_le_univ)
    have m : J ∈ Finset.powersetCard J.card Finset.univ := by simp
    rw [k0, ← h'.2.2 _ db J.card (by simpa using J.card_le_univ), ← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ _ m, Finset.sum_congr rfl fun I hI => key I fun q =>
      Finset.ne_of_mem_erase hI (Finset.eq_of_subset_of_card_le q (Finset.mem_powersetCard.1 (Finset.mem_of_mem_erase hI)).2.le).symm,
      add_left_inj] at e
    have : ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ J then 1 else 0) = fun i => (a i : ℤ) := funext fun i => by
      simp only [J, Pi.add_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rwa [this] at e
theorem PieriValues.unique {A : ℕ → R} {s s' : (Fin k → ℤ) → R}
    (p : PieriValues A s) (p' : PieriValues A s') (u : IsUnit (A k)) : s = s' := by
  funext a
  have pc : Finset.powersetCard k (Finset.univ : Finset (Fin k)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin k))
  have key : ∀ (n : ℕ) (a : Fin k → ℤ), (∀ i, 0 ≤ a i + n) → s a = s' a := fun n => by
    induction n with
    | zero =>
      intro a q
      convert pos p p' (toLex fun i => (a i).toNat) using 2 <;> ext i <;> simpa using q i
    | succ n ih =>
      intro a q
      by_cases d : Dom a
      · apply u.mul_right_inj.mp
        rw [← p.2.2 a d k le_rfl, ← p'.2.2 a d k le_rfl, pc, Finset.sum_singleton, Finset.sum_singleton]
        exact ih _ fun i => by have := q i; simp; omega
      · rw [p.2.1 _ d, p'.2.1 _ d]
  obtain ⟨t, ht⟩ := Finite.bddBelow_range a
  exact key t.natAbs a fun i => by have : t ≤ a i := ht ⟨i, rfl⟩; omega

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)) (n : ℕ)

def Specialization.atDepth (x : PadicAlgCl ℓ) : seriesCut ℓ n := seriesReduce ℓ n (s.entry x)

theorem Specialization.atDepth_apply {x : PadicAlgCl ℓ} (hx : x ∈ s.order) :
    s.atDepth n x = s.reduce n ⟨x,hx⟩ := by
  rw [atDepth,entry,dite_eq_left hx]
  rfl

theorem Specialization.atDepth_mul {x y : PadicAlgCl ℓ} (hx : x ∈ s.order) (hy : y ∈ s.order) :
    s.atDepth n (x*y) = s.atDepth n x * s.atDepth n y := by
  rw [s.atDepth_apply n (s.order.mul_mem hx hy),s.atDepth_apply n hx,s.atDepth_apply n hy]
  exact map_mul (s.reduce n) ⟨x,hx⟩ ⟨y,hy⟩

theorem Specialization.atDepth_sum {ι : Type} (I : Finset ι) {f : ι → (PadicAlgCl ℓ)}
    (h : ∀ i ∈ I, f i ∈ s.order) :
    s.atDepth n (∑ i ∈ I, f i) = ∑ i ∈ I, s.atDepth n (f i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,s.atDepth_apply n s.order.zero_mem]
    exact map_zero _
  | @insert i I hi ih =>
    have a := h i (Finset.mem_insert_self _ _)
    have b := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have c := s.order.sum_mem b
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih b,s.atDepth_apply n (s.order.add_mem a c),
      s.atDepth_apply n a,s.atDepth_apply n c]
    exact map_add (s.reduce n) ⟨_,a⟩ ⟨_,c⟩

def elementary (k : ℕ) (P : R[X]) (j : ℕ) : R := (-1)^j * P.coeff (k-j)

def Specialization.factors (A : Multiset (PadicAlgCl ℓ)) : (seriesCut ℓ n)[X] :=
  ((A.map fun x => X - C (s.entry x)).prod).map (seriesReduce ℓ n)

variable {s n} {A : Multiset (PadicAlgCl ℓ)}

theorem Specialization.coefficient (n : ℕ) (h : ∀ x ∈ A, x ∈ s.order)
    (c : A.card = k) (j : ℕ) (hj : j ≤ k) :
    A.esymm j ∈ s.order ∧ s.atDepth n (A.esymm j) = elementary k (s.factors n A) j := by
  have lift : ∃ Q : s.order[X], Q.map s.order.subtype = (A.map fun x => X - C x).prod ∧
      Q.map (s.reduce n) = s.factors n A := by
    clear c
    induction A using Multiset.induction_on with
    | empty => exact ⟨1,by simp,by simp [factors]⟩
    | @cons x A ih =>
      obtain ⟨Q,e,u⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
      have hx := h x (Multiset.mem_cons_self _ _)
      refine ⟨(X - C ⟨x,hx⟩)*Q,by simp [e],?_⟩
      simp only [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,u,factors,
        Multiset.map_cons,Multiset.prod_cons,entry,dite_eq_left hx]
      rfl
  obtain ⟨Q,e,u⟩ := lift
  have t (f : s.order →+* PadicAlgCl ℓ) : f (elementary k Q j) = elementary k (Q.map f) j := by
    simp [elementary]
  have eq : (elementary k Q j).val = A.esymm j := by
    rw [show (elementary k Q j).val = _ from t s.order.subtype,e,elementary,
      Multiset.prod_X_sub_C_coeff _ (by omega),c,Nat.sub_sub_self hj,← mul_assoc,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rw [← eq,s.atDepth_apply n (elementary k Q j).property,← u]
  refine ⟨(elementary k Q j).property,?_⟩
  change s.reduce n (elementary k Q j) = _
  simp [elementary]

theorem Specialization.pieri (n : ℕ) {σ : (Fin k → ℤ) → PadicAlgCl ℓ}
    (p : IsSch A σ) (m : ∀ a, σ a ∈ s.order) (h : ∀ x ∈ A, x ∈ s.order)
    (c : A.card = k) :
    PieriValues (elementary k (s.factors n A)) (s.atDepth n ∘ σ) := by
  refine ⟨?_,fun a d => ?_,fun a d j hj => ?_⟩
  · rw [comp_apply,p.1,s.atDepth_apply n s.order.one_mem]
    exact map_one _
  · rw [comp_apply,p.2.1 a d,s.atDepth_apply n s.order.zero_mem]
    exact map_zero _
  · obtain ⟨b,e⟩ := s.coefficient n h c j hj
    simp only [comp_apply]
    rw [← s.atDepth_sum n _ (fun _ _ => m _),p.2.2 a d j,s.atDepth_mul n b (m a),e]

theorem Specialization.last_unit (n : ℕ) (h : ∀ x ∈ A, x ∈ s.order) (c : A.card = k)
    (z : 0 ∉ A) (d : A.prod⁻¹ ∈ s.order) :
    IsUnit (elementary k (s.factors n A) k) := by
  obtain ⟨a,e⟩ := s.coefficient n h c k le_rfl
  have b : A.esymm k = A.prod := by
    obtain ⟨α,_,rfl⟩ := exists_fin_enumeration_ne_zero A c z
    have pc : Finset.powersetCard k (Finset.univ : Finset (Fin k)) = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin k))
    rw [Finset.esymm_map_val,pc,Finset.sum_singleton]
    rfl
  rw [b] at a e
  rw [← e]
  refine isUnit_iff_exists_inv.mpr ⟨s.atDepth n A.prod⁻¹,?_⟩
  rw [← s.atDepth_mul n a d,mul_inv_cancel₀ (Multiset.prod_ne_zero z),
    s.atDepth_apply n s.order.one_mem]
  exact map_one _

/-- The value is characterized by the reduced polynomial, including
when several distinct Satake parameters reduce to the same root. -/
def schurValue (k : ℕ) (P : R[X]) : (Fin k → ℤ) → R :=
  Classical.epsilon (PieriValues (elementary k P))

theorem Specialization.schur (n : ℕ) {σ : (Fin k → ℤ) → PadicAlgCl ℓ}
    (p : IsSch A σ) (m : ∀ a, σ a ∈ s.order) (h : ∀ x ∈ A, x ∈ s.order)
    (c : A.card = k) (z : 0 ∉ A) (d : A.prod⁻¹ ∈ s.order) :
    s.atDepth n ∘ σ = schurValue k (s.factors n A) := by
  have q := s.pieri n p m h c
  exact q.unique (Classical.epsilon_spec ⟨_,q⟩) (s.last_unit n h c z d)

open Lean in
run_cmd do
  for name in [``PieriValues.unique, ``Specialization.coefficient, ``Specialization.pieri,
      ``Specialization.last_unit, ``Specialization.schur] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
