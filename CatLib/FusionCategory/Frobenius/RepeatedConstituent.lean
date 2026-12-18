/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:47:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThinPair
public import CatLib.FusionCategory.Frobenius.PairedMinors
public import CatLib.FusionCategory.Frobenius.JointObstruction

/-! # Repeated constituents on small supports of full-span orbits -/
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

def DistinctColumns (V : Set I) (n : ℕ) (x : I) : Prop :=
  ∀ y ∈ piece C (n+1) x, y ∈ V → ∀ z ∈ piece C (n+1) x, z ∈ V → y ≠ z →
    ∃ b ∈ T (n+1), product b x y ≠ product b x z

theorem no_cross (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (distinct : DistinctColumns V n x)
    (thin : Thin V n x) (cov : h.Covers V n x y z)
    (hy : y ∈ piece C (n+1) x) (vy : y ∈ V) (ly : M a y y = 0)
    (hz : z ∈ piece C (n+1) x) (vz : z ∈ V) (lz : M a z z = 0)
    (hb : b ∈ T (n+1)) (lo : M a b b = 0)
    (cross : product b x y = 1 ∧ product b x (h.mate y) = 0 ∧
      product b x z = 0 ∧ product b x (h.mate z) = 1) : False := by
  have uy := h.diagonals y
  rw [ly,zero_add] at uy
  have ne : z ≠ h.mate y := fun e => zero_ne_one (lz.symm.trans (e.symm ▸ uy))
  obtain ⟨c,hc,diff⟩ := distinct _ hz vz _ (h.piece_mem hy) ((h.support test y).mpr vy) ne
  apply diff
  rcases h.lower c with lc|lc
  · exact (h.forced test out thin cov vy ly vz lz hb lo cross hc lc).1
  obtain ⟨e,f⟩ := h.forced test out thin cov vy ly vz lz hb lo cross (h.mate_stage hc) lc
  have tr (j : I) : product c x j =
      M a j j * product (h.mate c) x j + product (h.mate c) x (h.mate j) :=
    (congrArg (fun i => product i x j) (h.involutive c).symm).trans (h.mate_row lc x j)
  rw [tr z,tr (h.mate y),lz,uy,h.involutive y,zero_mul,one_mul,zero_add,f,add_comm]

theorem repeated_of_distinct (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (distinct : DistinctColumns V n x)
    (size : (survivors V n x).card ≤ 4) :
    ∃ b ∈ T (n+1), ∃ j ∈ V, 2 ≤ product b x j := by
  by_contra! no
  have thin : Thin V n x := fun b hb j hj => Int.le_of_lt_add_one (no b hb j hj)
  obtain ⟨i,hi,vi,_⟩ := test.meets n x
  obtain ⟨y,hy,vy,ly⟩ : ∃ y ∈ piece C (n+1) x, y ∈ V ∧ M a y y = 0 := by
    rcases h.lower i with e|e
    · exact ⟨i,hi,vi,e⟩
    exact ⟨_,h.piece_mem hi,(h.support test i).mpr vi,e⟩
  obtain ⟨z,hz,vz,lz,ne⟩ := h.second_pair test out thin hy vy ly
  have cov := h.covers_four test hy vy ly hz vz lz ne size
  obtain ⟨c,hc,diff⟩ := distinct _ hy vy _ hz vz ne.symm
  obtain ⟨b,hb,lo,ineq⟩ : ∃ b ∈ T (n+1), M a b b = 0 ∧
      (product b x y ≠ product b x z ∨ product b x (h.mate y) ≠ product b x (h.mate z)) := by
    rcases h.lower c with lc|lc
    · exact ⟨c,hc,lc,.inl diff⟩
    refine ⟨_,h.mate_stage hc,lc,.inr ?_⟩
    have tr := h.mate_row lc x
    rw [h.involutive c] at tr
    rwa [tr y,tr z,ly,lz,zero_mul,zero_mul,zero_add,zero_add] at diff
  rcases h.crossed test out thin cov vy ly vz lz hb lo ineq with e|e
  · exact h.no_cross test out distinct thin cov hy vy ly hz vz lz hb lo e
  exact h.no_cross test out distinct thin cov.swap hz vz lz hy vy ly hb lo e

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

theorem repeated (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (full : (univ.filter (· ∈ piece C (n+1) x)).card ≤ Module.finrank ℚ (orbitSpan (n+1) x))
    (size : (survivors V n x).card ≤ 4) :
    ∃ b ∈ T (n+1), ∃ j ∈ V, 2 ≤ product b x j :=
  h.repeated_of_distinct test out
    (fun _ hy _ _ hz _ ne => distinguish p hs full hy hz ne) size

open Residue in
theorem test_subset (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ Test V l ∧ V ⊆ bad C x := by
  rw [intrinsic_eq_spherical s p hs,squaredNorm_eq_pivotal_sq p hs,← div_pow] at fail
  obtain ⟨A,c,f,v,_,hx,hd,soc⟩ := reduce (fun i : I => pivotalDimension ℂ p i.rep)
    (fun i => pivotalDimension_isIntegral ℂ p i.rep) x
    (simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)) (fun h => fail (h.pow 2))
  obtain ⟨Q,k⟩ := reduction_kernel p hs s v hd
  obtain ⟨l,t⟩ := common_prime (reduced_character p hs v hd soc)
  refine ⟨_,l,?_,t,k.separates x (fun hit => hit hx)⟩
  exact fun hit => hit hx

theorem of_distinct_columns (h : FibonacciLoop a)
    (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep)
    (distinct : DistinctColumns (bad C x) n x)
    (size : (survivors (bad C x) n x).card ≤ 4) (thin : Thin (bad C x) n x) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,test,sub⟩ := test_subset p hs s x fail
  have small : (survivors V n x).card ≤ 4 := by
    refine (card_le_card ?_).trans size
    intro j hj
    obtain ⟨_,mem,hit⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,mem,sub hit⟩
  obtain ⟨b,hb,j,hj,high⟩ := h.repeated_of_distinct test out
    (fun u hu vu v hv vv => distinct u hu (sub vu) v hv (sub vv)) small
  have := thin b hb j (sub hj)
  omega

theorem of_six (h : FibonacciLoop a)
    (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep)
    (six : (univ.filter (· ∈ piece C (n+1) x)).card = 6)
    (span : 6 ≤ Module.finrank ℚ (orbitSpan (n+1) x)) (thin : Thin (bad C x) n x) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,test,sub⟩ := test_subset p hs s x fail
  have size := two_or_four h test out six
  obtain ⟨b,hb,j,hj,high⟩ := h.repeated p hs test out (six.trans_le span) (by omega)
  have := thin b hb j (sub hj)
  omega

end FibonacciLoop
end CatLib.Frobenius.DeligneExchange
