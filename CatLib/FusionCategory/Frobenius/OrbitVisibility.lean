/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:10:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitFlag

/-! # Simultaneous restrictions on the support across all left orbits -/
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

variable {R : SimpleClass C → Finset J →
  Submodule (integralClosure ℤ ℂ ⧸ P) (SimpleClass C → (integralClosure ℤ ℂ ⧸ P))}

variable (R) in
def flagSupport (x : I) : Set I := {i | (Pi.single i 1 : I → κ) ∉ R x univ}

omit [P.IsMaximal] in
private theorem expand_row (v : I → κ) : ∑ i, v i • (Pi.single i 1 : I → κ) = v := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

omit [P.IsMaximal] in
theorem OrbitFlags.flagSupport_subset (h : OrbitFlags p V l y n ρ R) (x : I) :
    flagSupport R x ⊆ retained V l y n x := by
  intro i hi
  exact by_contra fun no => hi ((h.localFlag x).missing i no)

theorem OrbitFlags.flagSupport_card (h : OrbitFlags p V l y n ρ R) (x : I) :
    Fintype.card J ≤ (univ.filter (· ∈ flagSupport R x)).card := by
  let U := univ.filter (· ∈ flagSupport R x)
  let Q := R x univ
  let w := fun i : U => Q.mkQ (Pi.single i.val 1)
  have full : Submodule.span (κ) (Set.range w) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨v,rfl⟩ := Q.mkQ_surjective z
    rw [← expand_row v,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hi : i ∈ flagSupport R x
    · exact Submodule.subset_span ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩
    have zero : Q.mkQ (Pi.single i 1) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact not_not.mp hi
    rw [zero]
    exact Submodule.zero_mem _
  have bnd := finrank_range_le_card (R := κ) w
  change finrank (κ) (Submodule.span (κ) (Set.range w)) ≤ Fintype.card U at bnd
  rw [full,finrank_top,Fintype.card_coe] at bnd
  simpa only [Q,(h.localFlag x).rank,card_univ] using bnd

omit [P.IsMaximal] in
theorem OrbitFlags.translate (h : OrbitFlags p V l y n ρ R) {i : I}
    (hi : i ∈ piece C n x) (out : i ∉ flagSupport R x) (t z : I) :
    (fun j => (N i z j : κ)) ∈ R t univ := by
  have hit := h.right x z t univ (Pi.single i 1) (not_not.mp out)
  have eq : actRow (rightBlock n x z) (Pi.single i 1 : I → κ) = fun j => (N i z j : κ) := by
    ext j
    simp [actRow,Pi.single_apply,ite_mul]
    simp [rightBlock,hi]
  rwa [eq] at hit

theorem flagSupport_second {v : I → κ} (hv : v ∈ R x univ) {j : I}
    (hj : j ∈ flagSupport R x) (nz : v j ≠ 0) :
    ∃ k ∈ flagSupport R x, k ≠ j ∧ v k ≠ 0 := by
  by_contra! no
  have h : (R x univ).mkQ v = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hv
  rw [← expand_row v,map_sum,sum_eq_single j] at h
  · rw [map_smul] at h
    have e := (smul_eq_zero.mp h).resolve_left nz
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at e
    exact hj e
  · intro i _ ne
    by_cases hit : i ∈ flagSupport R x
    · have eq : (v i • Pi.single i 1 : I → κ) = 0 := by ext; simp [no i hit ne]
      rw [eq,map_zero]
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact (R x univ).smul_mem _ (not_not.mp hit)
  simp



/-- Rows that can be applied to a discarded label. -/
def tensorMove (n : ℕ) (i : I) (r : I → ℤ) : Prop :=
  (∃ z, r = N i z) ∨ ∃ a ∈ T n, r = N a i

/-- A finite derivation discarding a coordinate. Each move only needs
to isolate an output within its own target orbit. -/
inductive Discard (V : Set I) (l : ℕ) (y : I) (n : ℕ) : I → Prop
  | start {i} (out : i ∉ retained V l y n i) : Discard V l y n i
  | step {i j} {r : I → ℤ} (prev : Discard V l y n i) (move : tensorMove n i r)
      (hit : ¬ (l : ℤ) ∣ r j)
      (rest : ∀ k ∈ piece C n j, k ≠ j → ¬ (l : ℤ) ∣ r k → Discard V l y n k) :
      Discard V l y n j

theorem OrbitFlags.move (h : OrbitFlags p V l y n ρ R) {i : I}
    (out : ∀ x, i ∉ flagSupport R x) {r : I → ℤ} (m : tensorMove n i r) (t : I) :
    (fun j => (r j : κ)) ∈ R t univ := by
  rcases m with ⟨z,rfl⟩ | ⟨a,ha,rfl⟩
  · exact h.translate ((piece_eq_iff n i i).mp rfl) (out i) t z
  have v := (h.localFlag t).act (S := univ) (v := Pi.single i 1) (not_not.mp (out t)) ha
  have e : actRow (N a) (Pi.single i 1 : I → κ) = fun j => (N a i j : κ) := by
    ext j
    simp [actRow,Pi.single_apply,ite_mul]
  rwa [e] at v

theorem OrbitFlags.discard (h : OrbitFlags p V l y n ρ R) (pl : (l : Zbar) ∈ P)
    (pr : l.Prime) {i : I} (hi : Discard V l y n i) :
    ∀ x, i ∉ flagSupport R x := by
  induction hi with
  | @start i out =>
    intro x hit
    obtain ⟨mem,v,den⟩ := h.flagSupport_subset x hit
    have e : piece C n i = piece C n x := (piece_eq_iff ..).mpr mem
    have eq : orbitIndex (B) i n = orbitIndex (B) x n := by
      let s := simpleDoubleDualIso (C := C) ℂ
      have z := (index_weight s i n).symm.trans (index_weight s x n)
      have w : weight C n i = weight C n x := by rw [weight,weight,e]
      rw [w] at z
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (mass_ne n x) z)
    refine out ⟨(piece_eq_iff ..).mp rfl,v,?_⟩
    unfold denominators
    rw [eq]
    exact den
  | @step i j r _ m nz _ ih rest =>
    intro x hit
    obtain ⟨k,hk,ne,nk⟩ := flagSupport_second (h.move ih m x) hit (nonzero_mod pl pr nz)
    have kj : k ∈ piece C n j := by
      rw [(piece_eq_iff ..).mpr (h.flagSupport_subset x hit).1]
      exact (h.flagSupport_subset x hk).1
    refine rest k kj ne ?_ x hk
    rintro ⟨a,e⟩
    apply nk
    have z : (l : κ) = 0 := by
      simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr pl)
    rw [e,Int.cast_mul,Int.cast_natCast,z,zero_mul]

theorem OrbitFlags.after_discard (h : OrbitFlags p V l y n ρ R)
    (pl : (l : Zbar) ∈ P) (pr : l.Prime) (x : I) :
    Fintype.card J ≤ ((O n x).filter (fun i => ¬ Discard V l y n i)).card := by
  apply (h.flagSupport_card x).trans
  apply card_le_card
  intro i hi
  have hit := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h.flagSupport_subset x hit).1⟩,
    fun dsc => h.discard pl pr dsc x hit⟩

end CatLib.Frobenius.Tower.OrbitDegree
