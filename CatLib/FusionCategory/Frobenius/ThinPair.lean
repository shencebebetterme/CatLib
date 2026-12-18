/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:45:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairNorm
public import CatLib.FusionCategory.Frobenius.FullSpanMinor

/-! # Multiplicities for a missing input with at most four survivors -/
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
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}
open Finset
local notation "M" => simpleFusionMatrix ℂ
variable {a : SimpleClass C}
open PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}
namespace FibonacciLoop
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {b z : SimpleClass C}

def Thin (V : Set I) (n : ℕ) (x : I) : Prop :=
  ∀ b ∈ T (n+1), ∀ j ∈ V, product b x j ≤ 1

omit [Fintype (SimpleClass C)] in
theorem nonnegative (b x j : I) : 0 ≤ product b x j := Int.natCast_nonneg _

theorem thin_row (h : FibonacciLoop a) (test : Test V l) (thin : Thin V n x)
    (hb : b ∈ T (n+1)) (low : M a b b = 0) (hit : y ∈ V) (lo : M a y y = 0) :
    0 ≤ product b x y ∧ 0 ≤ product b x (h.mate y) ∧
    product b x y + product b x (h.mate y) ≤ 1 := by
  have bound := thin _ (h.mate_stage hb) _ ((h.support test y).mpr hit)
  have hi := h.diagonals y
  rw [lo,zero_add] at hi
  rw [h.mate_row low,hi,one_mul,h.involutive y,add_comm] at bound
  exact ⟨nonnegative ..,nonnegative ..,bound⟩

theorem distinguish (p : PivotalStructure C) (hs : p.IsSpherical)
    (full : (univ.filter (· ∈ piece C (n+1) x)).card ≤ Module.finrank ℚ (orbitSpan (n+1) x))
    (hy : y ∈ piece C (n+1) x) (hz : z ∈ piece C (n+1) x) (ne : y ≠ z) :
    ∃ b ∈ T (n+1), product b x y ≠ product b x z := by
  by_contra! same
  let S := univ.filter (· ∈ piece C (n+1) x)
  let i : S := ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  let j : S := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have eq : (actionTable (n+1) x).col i = (actionTable (n+1) x).col j := by
    funext b
    exact congrArg (Int.cast : ℤ → ℚ) (same b.val (mem_filter.mp b.property).2)
  exact ne (congrArg Subtype.val ((full_columns p hs _ x full).injective eq))

theorem second_pair (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (thin : Thin V n x) (hy : y ∈ piece C (n+1) x) (hit : y ∈ V) (lo : M a y y = 0) :
    ∃ z ∈ piece C (n+1) x, z ∈ V ∧ M a z z = 0 ∧ z ≠ y := by
  obtain ⟨b,hb,occ⟩ := hy
  have nz : product b x y ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ))
  by_contra! no
  apply nz
  refine (h.vanish_small test hit lo (missing_product out b) ?_ ?_).1
  · intro j hj ne neq
    by_contra val
    have mem : j ∈ piece C (n+1) x :=
      ⟨b,hb,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp val))⟩
    rcases h.lower j with c|c
    · exact ne (no j mem hj c)
    exact neq (by rw [← no _ (h.piece_mem mem) ((h.support test j).mpr hj) c,h.involutive j])
  exact ⟨le_trans (by decide) (nonnegative ..),thin _ hb _ hit,
    le_trans (by decide) (nonnegative ..),thin _ hb _ ((h.support test y).mpr hit)⟩

def Covers (h : FibonacciLoop a) (V : Set I) (n : ℕ) (x y z : I) : Prop :=
  ∀ b ∈ T (n+1), ∀ j ∈ V, j ≠ y → j ≠ h.mate y → j ≠ z → j ≠ h.mate z → product b x j = 0

theorem Covers.swap {h : FibonacciLoop a} (cov : h.Covers V n x y z) :
    h.Covers V n x z y :=
  fun b hb j hj e f i k => cov b hb j hj i k e f

theorem covers_four (h : FibonacciLoop a) (test : Test V l)
    (hy : y ∈ piece C (n+1) x) (vy : y ∈ V) (ly : M a y y = 0)
    (hz : z ∈ piece C (n+1) x) (vz : z ∈ V) (lz : M a z z = 0)
    (ne : z ≠ y) (size : (survivors V n x).card ≤ 4) :
    h.Covers V n x y z := by
  have zy : z ≠ h.mate y := by
    intro e
    have := h.diagonals y
    rw [← e,ly,lz] at this
    norm_num at this
  have my : h.mate z ≠ y := by
    intro e
    exact zy (by rw [← e,h.involutive z])
  let F : Finset I := {y,h.mate y,z,h.mate z}
  have card : F.card = 4 := by
    simp [F,(h.ne y).symm,(h.ne z).symm,ne.symm,zy.symm,my.symm,h.involutive.injective.ne ne.symm]
  have sub : F ⊆ survivors V n x := by
    intro j hj
    simp only [F,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,hy,vy⟩
    · exact mem_filter.mpr ⟨mem_univ _,h.piece_mem hy,(h.support test _).mpr vy⟩
    · exact mem_filter.mpr ⟨mem_univ _,hz,vz⟩
    · exact mem_filter.mpr ⟨mem_univ _,h.piece_mem hz,(h.support test _).mpr vz⟩
  have eq := eq_of_subset_of_card_le sub (size.trans_eq card.symm)
  intro b hb j hj e i k q
  by_contra val
  have mem : j ∈ piece C (n+1) x :=
    ⟨b,hb,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp val))⟩
  have yes : j ∈ F := eq.symm ▸ (show j ∈ survivors V n x from mem_filter.mpr ⟨mem_univ _,mem,hj⟩)
  simp [F,e,i,k,q] at yes

theorem coupled (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (thin : Thin V n x) (cov : h.Covers V n x y z)
    (vy : y ∈ V) (ly : M a y y = 0)
    (hb : b ∈ T (n+1)) (lo : M a b b = 0)
    (zero : product b x z = 0) (zero' : product b x (h.mate z) = 0) :
    product b x y = 0 ∧ product b x (h.mate y) = 0 := by
  refine h.vanish_small test vy ly (missing_product out b) ?_ ?_
  · intro j hj e f
    by_cases k : j = z
    · exact k.symm ▸ zero
    by_cases i : j = h.mate z
    · exact i.symm ▸ zero'
    exact cov b hb j hj e f k i
  obtain ⟨_,_,_⟩ := h.thin_row test thin hb lo vy ly
  omega

theorem crossed (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (thin : Thin V n x) (cov : h.Covers V n x y z)
    (vy : y ∈ V) (ly : M a y y = 0) (vz : z ∈ V) (lz : M a z z = 0)
    (hb : b ∈ T (n+1)) (lo : M a b b = 0)
    (diff : product b x y ≠ product b x z ∨ product b x (h.mate y) ≠ product b x (h.mate z)) :
    (product b x y = 1 ∧ product b x (h.mate y) = 0 ∧
      product b x z = 0 ∧ product b x (h.mate z) = 1) ∨
    (product b x z = 1 ∧ product b x (h.mate z) = 0 ∧
      product b x y = 0 ∧ product b x (h.mate y) = 1) := by
  obtain ⟨_,_,_⟩ := h.thin_row test thin hb lo vy ly
  obtain ⟨_,_,_⟩ := h.thin_row test thin hb lo vz lz
  have yz := h.coupled test out thin cov vy ly hb lo
  have zy := h.coupled test out thin cov.swap vz lz hb lo
  omega

theorem forced (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (thin : Thin V n x) (cov : h.Covers V n x y z)
    (vy : y ∈ V) (ly : M a y y = 0) (vz : z ∈ V) (lz : M a z z = 0)
    (hb : b ∈ T (n+1)) (lo : M a b b = 0)
    (cross : product b x y = 1 ∧ product b x (h.mate y) = 0 ∧
      product b x z = 0 ∧ product b x (h.mate z) = 1)
    {c : I} (hc : c ∈ T (n+1)) (lc : M a c c = 0) :
    product c x z = product c x (h.mate y) ∧
    product c x (h.mate z) = product c x y + product c x (h.mate y) := by
  obtain ⟨p,q,r,s⟩ := cross
  have uy := h.diagonals y
  have uz := h.diagonals z
  rw [ly,zero_add] at uy
  rw [lz,zero_add] at uz
  have t := ((missing_product out c).add ((missing_product out b).smul (-product c x y))).add
    ((missing_product out (h.mate b)).smul (-product c x (h.mate y)))
  obtain ⟨_,_,_⟩ := h.thin_row test thin hc lc vy ly
  obtain ⟨_,_,_⟩ := h.thin_row test thin hc lc vz lz
  have res := h.vanish_small test vz lz t (by
    intro j hj e f
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases i : j = y
    · rw [i,h.mate_row lo,ly,p,q]
      ring
    by_cases k : j = h.mate y
    · rw [k,h.mate_row lo,uy,h.involutive y,p,q]
      ring
    rw [cov c hc j hj i k e f,cov b hb j hj i k e f,cov _ (h.mate_stage hb) j hj i k e f]
    ring) (by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.mate_row lo,lz,uz,h.involutive z,
      r,s,add_zero,zero_add,mul_one,mul_zero]
    omega)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.mate_row lo,lz,uz,h.involutive z,
    r,s,add_zero,zero_add,mul_one,mul_zero] at res
  omega

end FibonacciLoop
end CatLib.Frobenius.DeligneExchange
