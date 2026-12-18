/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:07:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceIndex

/-! # A spanning set detected modulo every prime

Rows with all numerators divisible by the prime can be eliminated
simultaneously. The integral change of rows is invertible over the
rationals since it reduces to the identity modulo the prime.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue Matrix
variable {l : ℕ}

theorem eliminate {J : Type*} [Fintype J] [DecidableEq J] (pr : l.Prime)
    (L : Submodule ℚ ℂ) (v : J → ℂ) (Z : Matrix J J ℤ)
    (rows : ∀ i, v i - (l : ℂ) * ∑ j, (Z i j : ℂ) * v j ∈ L) :
    ∀ i, v i ∈ L := by
  let : Fact l.Prime := ⟨pr⟩
  let P : Matrix J J ℤ := 1 - (l : ℤ) • Z
  let f := Int.castRingHom (ZMod l)
  have red : f.mapMatrix P = 1 := by
    ext i j
    by_cases h : i = j <;>
      simp only [P,f,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,
        Matrix.smul_apply,Matrix.one_apply] <;> simp [h]
  have nz : P.det ≠ 0 := by
    have h : f P.det = 1 := by rw [RingHom.map_det,red,Matrix.det_one]
    intro zero
    rw [zero,map_zero] at h
    exact zero_ne_one h
  let F := Int.castRingHom ℂ
  let R := F.mapMatrix P
  have r : ∀ i, (R *ᵥ v) i ∈ L := by
    have cast : R = 1 - (l : ℂ) • F.mapMatrix Z := by
      ext i j
      by_cases h : i = j <;>
        simp only [R,F,P,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,
          Matrix.smul_apply,Matrix.one_apply] <;> simp [h]
    rw [cast,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
    intro i
    simpa [Matrix.mulVec,dotProduct,F] using rows i
  intro i
  have h : ((F.mapMatrix P.adjugate) *ᵥ (R *ᵥ v)) i ∈ L := by
    rw [Matrix.mulVec,dotProduct]
    apply L.sum_mem
    intro j _
    simpa [F,Rat.smul_def] using L.smul_mem (P.adjugate i j : ℚ) (r j)
  rw [Matrix.mulVec_mulVec,show R = F.mapMatrix P from rfl,← map_mul,
    Matrix.adjugate_mul] at h
  have e : F.mapMatrix (P.det • (1 : Matrix J J ℤ)) = (P.det : ℂ) • (1 : Matrix J J ℂ) := by
    ext i j
    by_cases h : i = j <;>
      simp only [F,RingHom.mapMatrix_apply,Matrix.map_apply,
        Matrix.smul_apply,Matrix.one_apply] <;> simp [h]
  rw [e,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul] at h
  have nn : (P.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr nz
  simpa [Rat.smul_def,nn] using L.smul_mem (P.det : ℚ)⁻¹ h

def visible (n l : ℕ) (y : I) : Prop :=
  ∃ z ∈ piece C n y, ¬ (l : ℤ) ∣ (entry n y z).num

def visibleSet (n l : ℕ) (x : I) := {y ∈ piece C n x | visible n l y}

theorem visible_span (pr : l.Prime) (n : ℕ) (x : I) :
    space (visibleSet n l x) = space (piece C n x) := by
  let J := ↥(O n x)
  let v : J → ℂ := fun i => d i.val
  let L := space (visibleSet n l x)
  have row (i : J) : ∃ z : J → ℤ, v i - (l : ℂ) * ∑ j, (z j : ℂ) * v j ∈ L := by
    have hi := (mem_filter.mp i.property).2
    by_cases seen : visible n l i.val
    · refine ⟨fun _ => 0,?_⟩
      simpa [v,L] using (member (U := visibleSet n l x) (y := i.val) ⟨hi,seen⟩)
    unfold visible at seen
    push Not at seen
    obtain ⟨z,hz⟩ := row_content seen
    rw [(piece_eq_iff n i.val x).mpr hi,Int.cast_natCast,← sum_attach] at hz
    refine ⟨fun j => z j.val,?_⟩
    have eq : v i = (l : ℂ) * ∑ j : J, (z j.val : ℂ) * v j := by
      simpa only [attach_eq_univ] using hz
    rw [eq,sub_self]
    exact L.zero_mem
  choose Z eq using row
  have mem := eliminate pr L v (Matrix.of Z) eq
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact member (mem_filter.mp i.property).2.1
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i

theorem visible_card (pr : l.Prime) (n : ℕ) (x : I) :
    degree (piece C n x) ≤ (univ.filter (· ∈ visibleSet n l x)).card := by
  unfold degree
  rw [← visible_span pr n x]
  unfold space
  exact (finrank_range_le_card _).trans_eq (Fintype.card_coe _)

theorem entry_symm (hy : y ∈ piece C n x) : entry n x y = entry n y x := by
  have eq := (piece_eq_iff n y x).mpr hy
  have hx := (piece_eq_iff n x y).mp eq.symm
  rw [entry,entry,dite_eq_left hy,dite_eq_left hx]
  congr 1
  apply Subtype.ext
  change d x * d y / weight C n x = d y * d x / weight C n y
  rw [mul_comm,weight,weight,eq]

variable {V : Set (SimpleClass C)} {b : ℂ}

theorem visible_pair (test : ScalarTest s V l b) (pr : l.Prime)
    (hy : y ∈ visibleSet n l x) :
    ∃ z ∈ visibleSet n l x, ∃ σ : A, ∀ i ∉ V, Escapes (d i) l (σ (d y * d z)) := by
  obtain ⟨mem,z,hz,hit⟩ := hy
  obtain ⟨σ,e⟩ := entry_escapes test pr hz hit
  have zy := (piece_eq_iff n z y).mpr hz
  refine ⟨z,⟨(piece_eq_iff ..).mp (zy.trans ((piece_eq_iff ..).mpr mem)),
    y,(piece_eq_iff ..).mp zy.symm,?_⟩,σ,fun _ hi => e.separates test hi⟩
  rwa [← entry_symm hz]

theorem visible_survives (test : ScalarTest s V l b) (seen : visible n l y)
    (dn : IsDNumber (squaredNormOfIso ℂ (s y))) : y ∈ V := by
  obtain ⟨z,hz,hit⟩ := seen
  exact by_contra fun out => hit (entry_prime test out dn hz)

theorem space_subset {U W : Set I} (le : U ⊆ W) : space U ≤ space W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact member (le (mem_filter.mp i.property).2)

theorem surviving_span (test : ScalarTest s V l b) (pr : l.Prime)
    (dn : ∀ y ∈ piece C n x, y ∉ V → IsDNumber (squaredNormOfIso ℂ (s y))) :
    space (piece C n x ∩ V) = space (piece C n x) := by
  refine le_antisymm (space_subset Set.inter_subset_left) ?_
  rw [← visible_span pr n x]
  apply space_subset
  rintro i ⟨mem,seen⟩
  exact ⟨mem,by_contra fun out => out (visible_survives test seen (dn _ mem out))⟩

def SpanTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (V : Set I) (l : ℕ) : Prop :=
  EntryTest s V l ∧ ∀ n x,
    (∀ y ∈ visibleSet n l x, ∃ z ∈ visibleSet n l x,
      ∃ σ : A, ∀ i ∉ V, Escapes (d i) l (σ (d y * d z))) ∧
    ((∀ y ∈ piece C n x, y ∉ V → IsDNumber (squaredNormOfIso ℂ (s y))) →
      space (piece C n x ∩ V) = space (piece C n x))

theorem span_test (test : ScalarTest s V l b) (pr : l.Prime) : SpanTest s V l :=
  ⟨entry_test test pr,fun _ _ => ⟨fun _ => visible_pair test pr,surviving_span test pr⟩⟩

end CatLib.Frobenius.Tower.OrbitDegree
