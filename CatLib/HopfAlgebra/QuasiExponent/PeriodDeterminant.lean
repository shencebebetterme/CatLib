/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:33:13 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Transfer
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # A determinant detecting unipotent powers in a connected family -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open Module Finset
set_option backward.isDefEq.respectTransparency false

section
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (t : End k V) (N : ℕ)

theorem det_sum_of_unipotent (h : IsNilpotent (t - 1)) :
    LinearMap.det (∑ i ∈ range N, t^i) = (N : k) ^ finrank k V := by
  have a : Near t 1 := ⟨.one_right _,h⟩
  have b : IsNilpotent (algebraMap k (End k V) (N : k) - ∑ i ∈ range N, t^i) := by
    have e : algebraMap k (End k V) (N : k) = ∑ _i ∈ range N, (1 : End k V) := by simp
    rw [e,← sum_sub_distrib]
    apply Commute.isNilpotent_sum
    · intro i _
      simpa using (a.pow i).symm.nil
    · intro i j _ _
      exact (Commute.one_left _).sub_left
        ((Commute.one_right _).sub_right (Commute.pow_pow_self t i j))
  have e := LinearMap.eval_charpoly (algebraMap k (End k V) (N : k) - ∑ i ∈ range N, t^i) (N : k)
  rw [sub_sub_cancel,b.charpoly_eq_X_pow_finrank,Polynomial.eval_pow,Polynomial.eval_X] at e
  exact e.symm

theorem det_sum_of_nonunipotent (h : IsNilpotent (t^N - 1)) (e : ¬IsNilpotent (t - 1)) :
    LinearMap.det (∑ i ∈ range N, t^i) = 0 := by
  by_contra ne
  have u := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
  have c : Commute (∑ i ∈ range N, t^i) (t-1) := by
    rw [Commute,SemiconjBy,geom_sum_mul,mul_geom_sum]
  obtain ⟨m,hm⟩ := h
  rw [← geom_sum_mul,c.mul_pow] at hm
  exact e ⟨m,(u.pow m).mul_right_eq_zero.mp hm⟩

end

universe u
open PrimeSpectrum

/-- On a connected rational scheme a function taking only the values
zero and a fixed positive integer in residue fields is constant on field points. -/
theorem constant_zero {R : Type u} [CommRing R] [Algebra ℚ R]
    [PreconnectedSpace (PrimeSpectrum R)] (a : R) {b : ℕ} (hb : 0 < b)
    (h : ∀ (K : Type u) [Field K] [CharZero K] [Algebra R K],
      algebraMap R K a = 0 ∨ algebraMap R K a = b)
    {K L : Type u} [Field K] [Field L] (x : R →+* K) (y : R →+* L) :
    x a = 0 → y a = 0 := by
  have e : (zeroLocus ({a} : Set R))ᶜ = zeroLocus ({a-b} : Set R) := by
    ext p
    let F := p.asIdeal.ResidueField
    have : CharZero F := charZero_of_injective_ringHom
      ((algebraMap R F).comp (algebraMap ℚ R)).injective
    simp only [Set.mem_compl_iff,mem_zeroLocus,Set.singleton_subset_iff,SetLike.mem_coe,
      ← Ideal.algebraMap_residueField_eq_zero,map_sub,map_natCast,sub_eq_zero]
    have ne : (b : F) ≠ 0 := by exact_mod_cast hb.ne'
    rcases h F with w|w
    · rw [w]; simp [Ne.symm ne]
    · rw [w]; simp [ne]
  have hc : IsClopen (zeroLocus ({a} : Set R)) :=
    ⟨isClosed_zeroLocus _,isClosed_compl_iff.mp (by rw [e]; exact isClosed_zeroLocus _)⟩
  have m {E : Type u} [Field E] (z : R →+* E) :
      (⟨RingHom.ker z,RingHom.ker_isPrime z⟩ : PrimeSpectrum R) ∈ zeroLocus ({a} : Set R) ↔ z a = 0 := by
    rw [mem_zeroLocus,Set.singleton_subset_iff]
    rfl
  intro hx
  exact (m y).mp (by rw [hc.eq_univ ⟨_,(m x).mpr hx⟩]; trivial)

theorem endHom_pow {R S V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module S W]
    [IsScalarTower R S W] {f : V →ₗ[R] W} (j : IsBaseChange S f) (t : End R V) (n : ℕ) :
    j.endHom (t^n) = (j.endHom t)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,j.endHom_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    ext w
    induction w using j.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul _ _ h => simp only [map_smul,h]
    | tmul v => rw [End.mul_apply,j.endHom_comp_apply,j.endHom_comp_apply,
        j.endHom_comp_apply,End.mul_apply]

open scoped TensorProduct
open AntipodeLifting
variable (R A : Type u) [CommRing R] [Nontrivial R] [Ring A] [HopfAlgebra R A]
    [Module.Finite R A] [Module.Free R A]

def uniformBound := 2 * ((finrank R A)^2 * Nat.factorial ((finrank R A)^2))

def periodDet (n : ℕ) : R :=
  LinearMap.det (∑ i ∈ range (uniformBound R A), (transfer R A (uniformBound R A)^n)^i)

variable (K : Type u) [Field K] [CharZero K] [Algebra R K]
local notation "B" => K ⊗[R] A

omit [Module.Finite R A] [CharZero K] in
theorem uniformBound_eq : uniformBound R A = HopfExponent.bound K (B) := by
  unfold uniformBound HopfExponent.bound
  rw [Module.finrank_baseChange]

theorem periodDet_fiber (n : ℕ) :
    (qexp K (B) ∣ n ∧ algebraMap R K (periodDet R A n) =
      ((uniformBound R A : K)^((finrank R A)^2))) ∨
    (¬qexp K (B) ∣ n ∧ algebraMap R K (periodDet R A n) = 0) := by
  have hn : 0 < uniformBound R A := by
    rw [uniformBound_eq R A K]; exact HopfExponent.bound_pos K (B)
  have d : qexp K (B) ∣ uniformBound R A := by
    rw [uniformBound_eq R A K]; exact dvd_bound K (B)
  have h := transfer_test K (B) hn d
  unfold periodDet
  rw [← IsBaseChange.det_endHom K _ (inclusion R A K).end,map_sum]
  simp only [endHom_pow,transfer_baseChange]
  by_cases a : qexp K (B) ∣ n
  · refine Or.inl ⟨a,?_⟩
    rw [det_sum_of_unipotent _ _ ((h n).mp a)]
    change _ ^ finrank K ((B) →ₗ[K] (B)) = _
    rw [finrank_linearMap,finrank_baseChange,sq]
  · refine Or.inr ⟨a,det_sum_of_nonunipotent _ _ ?_ (mt (h n).mpr a)⟩
    rw [← pow_mul]
    exact (h _).mp (dvd_mul_of_dvd_right d n)

variable [Algebra ℚ R] [PreconnectedSpace (PrimeSpectrum R)]

omit [CharZero K] [Algebra R K] in
theorem periodDet_constant {L : Type u} [Field L] (x : R →+* K) (y : R →+* L) (n : ℕ) :
    x (periodDet R A n) = 0 → y (periodDet R A n) = 0 := by
  let := x.toAlgebra
  have hn : 0 < uniformBound R A := by
    rw [uniformBound_eq R A K]; exact HopfExponent.bound_pos K (B)
  apply constant_zero _ (pow_pos hn ((finrank R A)^2))
  intro E _ _ _
  rw [Nat.cast_pow]
  exact (periodDet_fiber R A E n).elim (fun h => .inr h.2) (fun h => .inl h.2)

variable (L : Type u) [Field L] [CharZero L] [Algebra R L]

/-- Etingof–Gelaki Lemma 4.1 over any connected rational base, with
no reducedness, finite-type or algebraic closure assumption. -/
theorem family : qexp K (K ⊗[R] A) = qexp L (L ⊗[R] A) := by
  have e (n : ℕ) : qexp K (B) ∣ n ↔ qexp L (L ⊗[R] A) ∣ n := by
    have hn : 0 < uniformBound R A := by
      rw [uniformBound_eq R A K]; exact HopfExponent.bound_pos K (B)
    rcases periodDet_fiber R A K n with ⟨h,t⟩|⟨h,t⟩ <;>
      rcases periodDet_fiber R A L n with ⟨g,s⟩|⟨g,s⟩
    · exact iff_of_true h g
    · have hz := periodDet_constant R A L (algebraMap R L) (algebraMap R K) n s
      rw [t] at hz
      exact False.elim ((pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) hz)
    · have hz := periodDet_constant R A K (algebraMap R K) (algebraMap R L) n t
      rw [s] at hz
      exact False.elim ((pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) hz)
    · exact iff_of_false h g
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

omit [Algebra R K] in
/-- The scalar extension at a single field-valued point. -/
def fiberQexp (x : R →+* K) : ℕ :=
  let := x.toAlgebra
  qexp K (K ⊗[R] A)

omit [Algebra R K] in
theorem fiberQexp_eq (x y : R →+* K) : fiberQexp R A K x = fiberQexp R A K y :=
  @family R A _ _ _ _ _ _ K _ _ x.toAlgebra _ _ K _ _ y.toAlgebra

end CatLib.QuasiExponent
