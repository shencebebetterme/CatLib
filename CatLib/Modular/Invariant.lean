/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:00:11 +08:00
-/
module

public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.GaloisParity

/-! # Modular invariants

A matrix of nonnegative integral multiplicities has vacuum multiplicity one
and commutes with both generators of the modular action. We express the
diagonal relation as a restriction on the support, so that the two twist
conventions and common scalar rescalings can be compared directly.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Matrix
set_option backward.isDefEq.respectTransparency false

variable {I J k : Type*} [Field k] [Fintype I] [Fintype J]

/-- A physical modular invariant for a distinguished label, Hopf matrix
and list of twists. -/
structure IsModularInvariant (o : I) (S : Matrix I I k) (t : I → k) (Z : Matrix I I k) : Prop where
  /-- Entries count multiplicities. -/
  multiplicity (a b : I) : ∃ n : ℕ, Z a b = n
  /-- The vacuum occurs exactly once. -/
  vacuum : Z o o = 1
  /-- Invariance under the Hopf matrix. -/
  commute : Commute S Z
  /-- Only objects of the same twist may be coupled. -/
  twist (a b : I) : Z a b ≠ 0 → t a = t b

namespace IsModularInvariant
variable {o : I} {S Z : Matrix I I k} {t : I → k}

theorem diagonal_iff [DecidableEq I] :
    Commute (Matrix.diagonal t) Z ↔ ∀ i j, Z i j ≠ 0 → t i = t j := by
  constructor
  · intro h i j n
    have e := congrFun (congrFun h.eq i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Z i j)] at e
    exact mul_right_cancel₀ n e
  · intro h
    show Matrix.diagonal t * Z = Z * Matrix.diagonal t
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases n : Z i j = 0
    · rw [n,mul_zero,zero_mul]
    rw [h i j n,mul_comm]

theorem diagonal [DecidableEq I] (h : IsModularInvariant o S t Z) :
    Commute (Matrix.diagonal t) Z := diagonal_iff.mpr h.twist

theorem one [DecidableEq I] (o : I) (S : Matrix I I k) (t : I → k) :
    IsModularInvariant o S t 1 where
  multiplicity a b := by
    by_cases h : a = b
    · subst b
      exact ⟨1,by rw [Matrix.one_apply_eq,Nat.cast_one]⟩
    · exact ⟨0,by rw [Matrix.one_apply_ne h,Nat.cast_zero]⟩
  vacuum := Matrix.one_apply_eq _
  commute := Commute.one_right _
  twist := diagonal_iff.mp (Commute.one_right _)

/-- A normalization of either generator by a nonzero scalar is immaterial. -/
theorem scale_iff {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsModularInvariant o (a • S) (fun i => b * t i) Z ↔ IsModularInvariant o S t Z := by
  constructor
  · intro h
    refine ⟨h.multiplicity,h.vacuum,?_,fun i j e => mul_left_cancel₀ hb (h.twist i j e)⟩
    have q := h.commute.eq
    rw [smul_mul_assoc,mul_smul_comm] at q
    exact smul_right_injective _ ha q
  · intro h
    refine ⟨h.multiplicity,h.vacuum,?_,fun i j e => congrArg (b * ·) (h.twist i j e)⟩
    show (a • S) * Z = Z * (a • S)
    rw [smul_mul_assoc,mul_smul_comm,h.commute.eq]

theorem inv_iff :
    IsModularInvariant o S (fun i => (t i)⁻¹) Z ↔ IsModularInvariant o S t Z :=
  ⟨fun h => ⟨h.multiplicity,h.vacuum,h.commute,fun i j e => inv_injective (h.twist i j e)⟩,
    fun h => ⟨h.multiplicity,h.vacuum,h.commute,fun i j e => congrArg Inv.inv (h.twist i j e)⟩⟩

/-- Reordering the labels transports both generators and the invariant. -/
theorem reindex_iff (e : J ≃ I) (j : J) (h : e j = o) :
    IsModularInvariant j (S.submatrix e e) (fun a => t (e a)) (Z.submatrix e e) ↔
      IsModularInvariant o S t Z := by
  subst o
  constructor
  · intro p
    refine ⟨?_,p.vacuum,?_,?_⟩
    · intro a b
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨l,rfl⟩ := e.surjective b
      exact p.multiplicity i l
    · have eq := p.commute.eq
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv] at eq
      exact Matrix.submatrix_injective e.surjective e.surjective eq
    · intro a b
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨l,rfl⟩ := e.surjective b
      exact p.twist i l
  · intro p
    refine ⟨fun i l => p.multiplicity _ _,p.vacuum,?_,fun i l => p.twist _ _⟩
    show S.submatrix e e * Z.submatrix e e = Z.submatrix e e * S.submatrix e e
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,p.commute.eq]

/-- Count the invariant matrices using any equivalent labelling. -/
theorem ncard_reindex {A X Y : Type*} (e : Y ≃ X)
    (P : Matrix X X A → Prop) (Q : Matrix Y Y A → Prop)
    (h : ∀ Z, P Z ↔ Q (Z.submatrix e e)) :
    {Z | P Z}.ncard = {Z | Q Z}.ncard := by
  have eq : (fun Z : Matrix X X A => Z.submatrix e e) '' {Z | P Z} = {Z | Q Z} := by
    ext M
    constructor
    · rintro ⟨Z,p,rfl⟩
      exact (h Z).mp p
    · intro q
      let Z := M.submatrix e.symm e.symm
      have u : Z.submatrix e e = M := by ext i j; simp [Z]
      exact ⟨Z,(h Z).mpr (u.symm ▸ (show Q M from q)),u⟩
  rw [← eq, Set.ncard_image_of_injective _
    (Matrix.submatrix_injective e.surjective e.surjective)]

end IsModularInvariant

/-- An invariant for a modular datum, with its own choice of twist convention. -/
def ModularDatum.IsInvariant [DecidableEq I] (d : ModularDatum k I) (Z : Matrix I I k) : Prop :=
  IsModularInvariant d.vacuum d.S (fun i => d.T i) Z

section Ribbon
open FusionCenter
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)
local notation "L" => SimpleClass C

/-- The vacuum and both matrices are taken directly from the ribbon category. -/
def RibbonStructure.IsInvariant (Z : Matrix L L k) : Prop :=
  IsModularInvariant (fusionUnitClass k) (r.sMatrix k) (twistScalar k r) Z

variable [CharZero k] (hm : r.IsModular k)

/-- CatLib's modular datum uses inverse twists, which give the same invariants. -/
theorem FusionCenter.modularDatumOfRibbon_invariant_iff (Z : Matrix L L k) :
    (modularDatumOfRibbon k r hm).IsInvariant Z ↔ r.IsInvariant k Z :=
  IsModularInvariant.inv_iff (t := twistScalar k r)

include hm in
/-- Galois parity and simultaneous permutation of all multiplicities, for
every invariant of a modular ribbon category. -/
theorem FusionCenter.ribbon_invariant_parity {δ : k}
    (hδ : δ ^ 2 = ∑ a, ribbonSimpleDimensionOver k r a ^ 2) (σ : k ≃+* k) :
    ∃ π : Equiv.Perm L, ∃ ε : L → k, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      (∀ a i, σ (r.sMatrix k i a / δ) = ε a * (r.sMatrix k i (π a) / δ)) ∧
      ∀ Z : Matrix L L k, r.IsInvariant k Z → ∀ i j,
        Z i j = Z (π i) (π j) ∧ (Z i j ≠ 0 → ε i = ε j) := by
  obtain ⟨π,ε,sign,move,p⟩ := ribbon_galois_parity k r hm hδ σ
  refine ⟨π,ε,sign,move,fun Z h i j => ?_⟩
  choose n hn using (show IsModularInvariant _ _ _ Z from h).multiplicity
  let N : Matrix L L ℕ := Matrix.of n
  have e : N.map (Nat.cast : ℕ → k) = Z := Matrix.ext fun a b => (hn a b).symm
  obtain ⟨q,s⟩ := p N (by rw [e]; exact h.commute) i j
  rw [← e, Matrix.map_apply, Matrix.map_apply]
  exact ⟨congrArg Nat.cast q,fun ne => s fun z => ne (by rw [z,Nat.cast_zero])⟩

end Ribbon
end CatLib
