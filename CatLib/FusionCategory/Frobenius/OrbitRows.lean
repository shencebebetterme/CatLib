/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:13:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitVisibility

/-! # Integer row certificates using tensor products between orbits -/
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


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

attribute [local instance] Ideal.Quotient.field
variable {J : Type*} [Fintype J] {ρ : J → (ℂ ≃ₐ[ℚ] ℂ)} [P.IsMaximal]
local notation "κ" => ((Zbar) ⧸ P)
local notation "π" => Ideal.Quotient.mk P
variable {p : PivotalStructure C}
local notation "δ" p:arg i:arg => pivotalDimension ℂ p (SimpleClass.rep i)

local notation "N" => PrimeOrbit.product
local notation "U" n:arg => univ.filter (· ∈ T n)

variable {R : SimpleClass C → Finset J →
  Submodule (integralClosure ℤ ℂ ⧸ P) (SimpleClass C → (integralClosure ℤ ℂ ⧸ P))}

/-- Integral certificates evaluated only modulo the rational prime.
Rows are indexed by their current orbit. A right move first restricts
the input to that orbit and then selects any new target orbit. -/
inductive OrbitRow (V : Set I) (l : ℕ) (y : I) (n : ℕ) : I → (I → ℤ) → Prop
  | missing (x i : I) (out : i ∉ retained V l y n x) : OrbitRow V l y n x (Pi.single i 1)
  | discarded (x i : I) (hi : Discard V l y n i) : OrbitRow V l y n x (Pi.single i 1)
  | add {x v w} (a : OrbitRow V l y n x v) (b : OrbitRow V l y n x w) :
      OrbitRow V l y n x (v + w)
  | scale {x v} (m : ℤ) (a : OrbitRow V l y n x v) : OrbitRow V l y n x (m • v)
  | left {x v} (a : I) (ha : a ∈ T n) (h : OrbitRow V l y n x v) :
      OrbitRow V l y n x (actRow (N a) v)
  | right {x v} (z t : I) (h : OrbitRow V l y n x v) :
      OrbitRow V l y n t (actRow (rightBlock n x z) v)
  | reduce {x v w} (m : ℤ) (nz : ¬ (l : ℤ) ∣ m) (h : OrbitRow V l y n x v)
      (eq : ∀ j, (l : ℤ) ∣ v j - m * w j) : OrbitRow V l y n x w

omit [P.IsMaximal] [Fintype (SimpleClass C)] in
private theorem single_cast (i : I) :
    (fun j => ((Pi.single i 1 : I → ℤ) j : κ)) = Pi.single i 1 := by
  ext j
  by_cases e : j = i <;> simp [e]

omit [P.IsMaximal] in
private theorem action_cast (F : I → I → ℤ) (v : I → ℤ) :
    (fun j => ((actRow F v j : ℤ) : κ)) = actRow F (fun j => (v j : κ)) := by
  ext j
  simp [actRow]

theorem OrbitFlags.row (h : OrbitFlags p V l y n ρ R) (pl : (l : Zbar) ∈ P)
    (pr : l.Prime) {v : I → ℤ} (hv : OrbitRow V l y n x v) :
    (fun i => (v i : κ)) ∈ R x univ := by
  induction hv with
  | missing x i out =>
    rw [single_cast]
    exact (h.localFlag x).missing i out
  | discarded x i dsc =>
    rw [single_cast]
    exact not_not.mp (h.discard pl pr dsc x)
  | @add x u v _ _ a b =>
    simpa only [Pi.add_apply,Int.cast_add,Pi.add_def] using (R x univ).add_mem a b
  | @scale x v m _ a =>
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Pi.smul_def,smul_eq_mul] using
      (R x univ).smul_mem (m : κ) a
  | @left x v a ha _ ih =>
    rw [action_cast]
    exact (h.localFlag x).act ih ha
  | @right x v z t _ ih =>
    rw [action_cast]
    exact h.right x z t _ _ ih
  | @reduce x v w m nz _ eq ih =>
    have z : (l : κ) = 0 := by
      simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr pl)
    have e : (fun j => (v j : κ)) = (m : κ) • (fun j => (w j : κ)) := by
      ext j
      obtain ⟨q,e⟩ := eq j
      rw [Pi.smul_apply,smul_eq_mul,← sub_eq_zero,← Int.cast_mul,← Int.cast_sub,
        e,Int.cast_mul,Int.cast_natCast,z,zero_mul]
    rw [e] at ih
    simpa only [inv_smul_smul₀ (nonzero_mod pl pr nz)] using
      (R x univ).smul_mem (m : κ)⁻¹ ih

theorem OrbitFlags.row_rank (h : OrbitFlags p V l y n ρ R) (pl : (l : Zbar) ∈ P)
    (pr : l.Prime) {ι : Type*} [Fintype ι] (r : ι → I → ℤ)
    (cert : ∀ j, OrbitRow V l y n x (r j))
    (li : LinearIndependent (κ) (fun j i => (r j i : κ))) :
    Fintype.card J + Fintype.card ι ≤ Fintype.card I := by
  let w (j : ι) : R x univ := ⟨_,h.row pl pr (cert j)⟩
  have free : LinearIndependent (κ) w :=
    LinearIndependent.of_comp (R x univ).subtype (by exact li)
  have rank := (R x univ).finrank_quotient_add_finrank
  rw [(h.localFlag x).rank,card_univ,Module.finrank_pi] at rank
  exact (Nat.add_le_add_left free.fintype_card_le_finrank _).trans_eq rank

/-- A criterion involving only integer fusion moves after the initial
dimension and index tests. No residue-field or flag witness is required. -/
theorem of_orbit_rows (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (kill : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n y) →
      ∃ n x, ∀ i ∈ piece C n x, OrbitRow (bad C y) l y n x (Pi.single i 1)) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s y)) := by
  apply of_no_flags p hs s
  intro l pr sq P pm pl flags
  obtain ⟨n,x,rows⟩ := kill l pr sq
  let ρ : Fin 1 → A := fun _ => AlgEquiv.refl
  have sep : Separated (C := C) n ρ := fun i j ne => False.elim (ne (Subsingleton.elim i j))
  obtain ⟨R,h⟩ := flags n 1 ρ sep (fun _ => rfl)
  have bnd := h.flagSupport_card x
  rw [Fintype.card_fin] at bnd
  obtain ⟨i,hit⟩ := card_pos.mp bnd
  have hi := (mem_filter.mp hit).2
  have z := h.row pl pr (rows i (h.flagSupport_subset x hi).1)
  rw [single_cast] at z
  exact hi z



/-- A nonsingular matrix modulo the prime needs at least one free row
per local conjugate. All other rows may come from different derivations. -/
theorem OrbitFlags.dvd_det (h : OrbitFlags p V l y n ρ R) (pl : (l : Zbar) ∈ P)
    (pr : l.Prime) (x : I) (F : Matrix I I ℤ) (free : Finset I)
    (few : free.card < Fintype.card J)
    (cert : ∀ i ∉ free, OrbitRow V l y n x (F i)) :
    (l : ℤ) ∣ F.det := by
  by_contra nz
  have ne : (Int.castRingHom (κ)) F.det ≠ 0 := nonzero_mod pl pr nz
  rw [RingHom.map_det] at ne
  have li := Matrix.linearIndependent_rows_of_det_ne_zero ne
  have bnd := h.row_rank pl pr (fun i : ↥(freeᶜ) => F i.val)
    (fun i => cert i.val (mem_compl.mp i.property))
    (li.comp (fun i : ↥(freeᶜ) => i.val) Subtype.val_injective)
  rw [Fintype.card_coe] at bnd
  have e := card_add_card_compl free
  omega

/-- An integer determinant test for the divisibility theorem. At each
candidate prime it suffices to produce one matrix with invertible
reduction in a single orbit at a single stage. -/
theorem of_orbit_determinants (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (kill : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n y) →
      ∃ n x, ∃ F : Matrix I I ℤ, (∀ i, OrbitRow (bad C y) l y n x (F i)) ∧ ¬ (l : ℤ) ∣ F.det) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s y)) := by
  apply of_no_flags p hs s
  intro l pr sq P pm pl flags
  obtain ⟨n,x,F,rows,nz⟩ := kill l pr sq
  let ρ : Fin 1 → A := fun _ => AlgEquiv.refl
  have sep : Separated (C := C) n ρ := fun i j ne => False.elim (ne (Subsingleton.elim i j))
  obtain ⟨R,h⟩ := flags n 1 ρ sep (fun _ => rfl)
  exact nz (h.dvd_det pl pr x F ∅ (by simp) (fun i _ => rows i))

theorem of_right_elimination (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (kill : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n y) →
      ∃ n x, ∀ i ∈ piece C n x, Discard (bad C y) l y n i) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s y)) := by
  apply of_orbit_rows p hs s
  intro l pr sq
  obtain ⟨n,x,all⟩ := kill l pr sq
  exact ⟨n,x,fun i hi => .discarded x i (all i hi)⟩

end CatLib.Frobenius.Tower.OrbitDegree
