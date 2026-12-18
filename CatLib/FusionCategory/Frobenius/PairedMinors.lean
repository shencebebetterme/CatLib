/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:39:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciPairs
public import CatLib.FusionCategory.Frobenius.FullSpanMinor

/-! # Smaller determinants after deleting Fibonacci partners

One can keep the actual surviving columns or any superset in the
orbit. Full rational span guarantees a nonzero determinant for each
choice. All row selections are tested at the very same prime.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
variable {x : SimpleClass C}
open Finset
variable {a : SimpleClass C}
open PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ}

def remaining (h : FibonacciLoop a) (n : ℕ) (x : I) :=
  ((univ.filter (· ∈ piece C (n+1) x)).erase x).erase (h.mate x)

theorem remaining_card (h : FibonacciLoop a) (n : ℕ) (x : I) :
    (remaining h n x).card = (univ.filter (· ∈ piece C (n+1) x)).card - 2 := by
  have mem := (piece_eq_iff (C := C) (n+1) x x).mp rfl
  unfold remaining
  rw [card_erase_of_mem (mem_erase.mpr ⟨h.ne x,mem_filter.mpr ⟨mem_univ _,h.piece_mem mem⟩⟩),
    card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,mem⟩),Nat.sub_sub]

theorem surviving_subset (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V) (n : ℕ) :
    survivors V n x ⊆ remaining h n x := by
  intro i hi
  obtain ⟨_,mem,hit⟩ := mem_filter.mp hi
  exact mem_erase.mpr ⟨fun e => h.missing test out (e ▸ hit),
    mem_erase.mpr ⟨fun e => out (e ▸ hit),mem_filter.mpr ⟨mem_univ _,mem⟩⟩⟩

theorem two_or_four (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (six : (univ.filter (· ∈ piece C (n+1) x)).card = 6) :
    (survivors V n x).card = 2 ∨ (survivors V n x).card = 4 := by
  have le := card_le_card (surviving_subset h test out n)
  rw [remaining_card,six] at le
  obtain ⟨j,hj,hit,_⟩ := test.meets n x
  have pos : 0 < (survivors V n x).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hit⟩⟩
  obtain ⟨k,hk⟩ := h.even_support test n x
  omega

def columns (S : Finset I) (j : Fin S.card) : I := ((Fintype.equivFinOfCardEq
  (Fintype.card_coe S)).symm j).val

omit [Fintype (SimpleClass C)] in
theorem column_range (S : Finset I) (j : I) : j ∈ Set.range (columns S) ↔ j ∈ S := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro hj
  obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem det_dvd (test : Test V l) (out : x ∉ V) {S : Finset I} (sub : survivors V n x ⊆ S)
    {b : Fin S.card → I} (hb : ∀ i, b i ∈ T (n+1))
    {m : ℤ} (dvd : stageDet x (columns S) b ∣ m * (g : ℤ)) : (l : ℤ) ∣ m := by
  have cover (j : I) (mem : j ∈ piece C (n+1) x) (hit : j ∈ V) : j ∈ Set.range (columns S) :=
    (column_range S j).mpr (sub (mem_filter.mpr ⟨mem_univ _,mem,hit⟩))
  apply test.minor n x (columns S) (fun i => product (b i) x) (fun i => missing_product out _) cover _ dvd
  intro i j hit nz
  exact cover j ⟨_,hb i,(Perron.occurs ..).mpr (by
    unfold product at nz
    unfold Perron.N
    exact_mod_cast nz)⟩ hit

def PairedTest (V : Set I) (l : ℕ) : Prop :=
  ∃ (a : I) (h : FibonacciLoop a),
    (∀ n x, Even (univ.filter (· ∈ piece C n x)).card ∧ Even (survivors V n x).card) ∧
    (∀ x : I, h.mate x ∈ V ↔ x ∈ V) ∧
    (∀ W : Set I, ¬ Crosses C W → ∀ x : I, h.mate x ∈ W ↔ x ∈ W) ∧
    ∀ n x, x ∉ V → (univ.filter (· ∈ piece C (n+1) x)).card = 6 →
      ((survivors V n x).card = 2 ∨ (survivors V n x).card = 4) ∧
      survivors V n x ⊆ remaining h n x ∧
      ∀ S : Finset I, survivors V n x ⊆ S → S ⊆ remaining h n x →
        (∃ b : Fin S.card → I, (∀ i, b i ∈ T (n+1)) ∧ stageDet x (columns S) b ≠ 0) ∧
        (∀ b : Fin S.card → I, (∀ i, b i ∈ T (n+1)) → ∀ m : ℤ,
          stageDet x (columns S) b ∣ m * (g : ℤ) → (l : ℤ) ∣ m)

theorem paired_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (span : ∀ n u, 6 ≤ Module.finrank ℚ (orbitSpan (C := C) n u)) (test : Test V l)
    (loop : FibonacciLoop a) : PairedTest V l := by
  refine ⟨a,loop,fun n x => ⟨loop.even_orbit n x,loop.even_support test n x⟩,loop.support test,
    fun _ closed => loop.closed_support closed,
    fun n x out six => ⟨two_or_four loop test out six,surviving_subset loop test out n,
      fun S lo hi => ⟨?_,fun b hb _ dvd => det_dvd test out lo hb dvd⟩⟩⟩
  apply select_stage p hs (n+1) x (six.trans_le (span _ _))
  · intro i j e
    exact (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.injective (Subtype.ext e)
  intro i
  have mem := hi ((column_range S _).mp (Set.mem_range_self i))
  exact (mem_filter.mp (mem_erase.mp (mem_erase.mp mem).2).2).2

theorem of_paired_minors (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep) (h : FibonacciLoop a)
    (exclude : ∀ q : ℕ, q.Prime →
      ∃ b : Fin (remaining h n x).card → I, (∀ i, b i ∈ T (n+1)) ∧
        ∃ m : ℤ, stageDet x (columns (remaining h n x)) b ∣ m * (g : ℤ) ∧ ¬ (q : ℤ) ∣ m) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,r,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨q,t⟩ := common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun hit => hit hx
  obtain ⟨b,hb,m,dvd,ne⟩ := exclude q t.prime
  exact ne (det_dvd t out (surviving_subset h t out n) hb dvd)

end CatLib.Frobenius.DeligneExchange
