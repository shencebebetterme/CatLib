/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:04:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.DimensionCoordinates

/-! # The three characters outside the Perron pair -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

namespace Frame
variable (S : Frame C)

theorem orbit_eq : rowOrbit d = {d,S.other} := by
  have coe : (↑(rowOrbit d) : Set R) = Set.range (fun σ : G => σ.toRingHom.comp d) := by
    ext χ
    exact mem_rowOrbit _ _
  have card : (rowOrbit d).card = 2 := by
    rw [← Set.ncard_coe_finset,coe,← Nat.card_coe_set_eq,
      perron_orbit_card S.rank S.irr,S.degree]
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro χ h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact self_mem_rowOrbit _
    · exact comp_mem_rowOrbit d S.σ
  · simp [card,S.distinct.symm]

variable [Fintype (GrothendieckRing C →+* ℂ)]

/-- Characters outside the two Perron rows. -/
def rest := (Finset.univ.erase d).erase S.other

theorem mem_rest {χ : R} : χ ∈ S.rest ↔ χ ≠ d ∧ χ ≠ S.other := by
  simp [rest,and_comm]

theorem rest_card : S.rest.card = 3 := by
  simp only [rest,Finset.card_erase_of_mem (show S.other ∈ Finset.univ.erase d by
    simp [S.distinct]),Finset.card_erase_of_mem (Finset.mem_univ d),
    Finset.card_univ,row_card S.rank]

theorem rest_stable {χ : R} (h : χ ∈ S.rest) (σ : G) : σ.toRingHom.comp χ ∈ S.rest := by
  have rem (ψ : R) : ψ ∈ S.rest ↔ ψ ∉ rowOrbit d := by
    simp [S.mem_rest,S.orbit_eq]
  rw [rem] at h ⊢
  intro e
  apply h
  have z : σ.symm.toRingHom.comp (σ.toRingHom.comp χ) = χ :=
    RingHom.ext fun x => σ.symm_apply_apply _
  exact z ▸ rowOrbit_closed d σ.symm _ e

theorem rest_sum {V : Type*} [AddCommMonoid V] (v : R → V) : ∑ χ, v χ = v d + v S.other + ∑ χ ∈ S.rest, v χ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),← Finset.add_sum_erase _ _
    (show S.other ∈ Finset.univ.erase d by simp [S.distinct]),add_assoc]
  rfl

theorem rest_integer (v : R → ℂ) (int : ∀ χ, IsIntegral ℤ (v χ))
    (equiv : ∀ (σ : G) χ, v (σ.toRingHom.comp χ) = σ (v χ)) :
    ∃ z : ℤ, (z:ℂ) = ∑ χ ∈ S.rest, v χ := by
  apply integer_of_fixed_complex (IsIntegral.sum _ fun χ _ => int χ)
  intro σ
  rw [map_sum]
  refine Finset.sum_bij (fun χ _ => σ.toRingHom.comp χ) (fun _ h => S.rest_stable h σ)
    ?_ ?_ (fun χ _ => (equiv σ χ).symm)
  · intro χ _ ψ _ e
    exact RingHom.ext fun x => σ.injective (DFunLike.congr_fun e x)
  · intro χ h
    exact ⟨_,S.rest_stable h σ.symm,RingHom.ext fun x => σ.apply_symm_apply _⟩

/-- An ordering of the three complementary characters. -/
structure Triple (χ ψ ξ : GrothendieckRing C →+* ℂ) : Prop where
  left : χ ≠ ψ
  outer : χ ≠ ξ
  right : ψ ≠ ξ
  cover : S.rest = {χ,ψ,ξ}

variable {S} {χ ψ ξ : GrothendieckRing C →+* ℂ}

theorem Triple.sum (T : S.Triple χ ψ ξ) {V : Type*} [AddCommMonoid V] (v : R → V) :
    ∑ ρ ∈ S.rest, v ρ = v χ + v ψ + v ξ := by
  rw [T.cover,Finset.sum_insert (by simp [T.left,T.outer]),
    Finset.sum_insert (by simp [T.right]),Finset.sum_singleton,add_assoc]

theorem Triple.full_sum (T : S.Triple χ ψ ξ) {V : Type*} [AddCommMonoid V] (v : R → V) :
    ∑ ρ, v ρ = v d + v S.other + (v χ + v ψ + v ξ) := by
  rw [S.rest_sum,T.sum]

theorem Triple.mem (T : S.Triple χ ψ ξ) {ρ : R} :
    ρ ∈ S.rest ↔ ρ = χ ∨ ρ = ψ ∨ ρ = ξ := by
  rw [T.cover]
  simp

theorem Triple.swap (T : S.Triple χ ψ ξ) : S.Triple ψ χ ξ :=
  ⟨T.left.symm,T.right,T.outer,T.cover.trans (by ext; simp; tauto)⟩

theorem Triple.cycle (T : S.Triple χ ψ ξ) : S.Triple ξ χ ψ :=
  ⟨T.outer.symm,T.right.symm,T.left,T.cover.trans (by ext; simp; tauto)⟩


theorem complete (hχ : χ ∈ S.rest) (hψ : ψ ∈ S.rest) (ne : χ ≠ ψ) :
    ∃ ξ : R, S.Triple χ ψ ξ := by
  have p : ψ ∈ S.rest.erase χ := Finset.mem_erase.mpr ⟨ne.symm,hψ⟩
  have c : ((S.rest.erase χ).erase ψ).card = 1 := by
    rw [Finset.card_erase_of_mem p,Finset.card_erase_of_mem hχ,S.rest_card]
  obtain ⟨ξ,e⟩ := Finset.card_eq_one.mp c
  have l := Finset.mem_erase.mp (show ξ ∈ (S.rest.erase χ).erase ψ by rw [e]; simp)
  have r := Finset.mem_erase.mp l.2
  refine ⟨ξ,ne,r.1.symm,l.1.symm,?_⟩
  rw [← e,Finset.insert_erase p,Finset.insert_erase hχ]

theorem sorted (S : Frame C) :
    ∃ χ ψ ξ : R, S.Triple χ ψ ξ ∧ (dualCodegree χ).re ≤ (dualCodegree ψ).re ∧
      (dualCodegree ψ).re ≤ (dualCodegree ξ).re := by
  let w (χ : R) := (dualCodegree χ).re
  obtain ⟨χ,a,h⟩ := Finset.exists_min_image S.rest w
    (Finset.card_pos.mp (by rw [S.rest_card]; decide))
  obtain ⟨ψ,b,g⟩ := Finset.exists_min_image (S.rest.erase χ) w
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem a,S.rest_card]; decide))
  obtain ⟨ne,b'⟩ := Finset.mem_erase.mp b
  obtain ⟨ξ,T⟩ := complete a b' ne.symm
  exact ⟨χ,ψ,ξ,T,h _ b',g _ (Finset.mem_erase.mpr
    ⟨T.outer.symm,T.mem.mpr (Or.inr (Or.inr rfl))⟩)⟩

theorem Triple.fixed (T : S.Triple χ ψ ξ) {n : ℕ} (hx : dualCodegree χ = n)
    (hy : dualCodegree ψ ≠ n) (hz : dualCodegree ξ ≠ n) (σ : G) :
    σ.toRingHom.comp χ = χ := by
  have c := T.mem.mp (S.rest_stable (T.mem.mpr (Or.inl rfl)) σ)
  have w : dualCodegree (σ.toRingHom.comp χ) = n := by rw [dualCodegree_comp,hx,map_natCast]
  rcases c with e|e|e
  · exact e
  · exact (hy (e ▸ w)).elim
  · exact (hz (e ▸ w)).elim

theorem Triple.integral (T : S.Triple χ ψ ξ) {n : ℕ} (hx : dualCodegree χ = n)
    (hy : dualCodegree ψ ≠ n) (hz : dualCodegree ξ ≠ n) : isIntegralRow χ := by
  exact isIntegralRow_of_fixed χ (T.fixed hx hy hz)

theorem perron_orthogonal (h : χ ∈ S.rest) :
    ∑ i : I, χ (of i.rep) * d (of i.rep) = 0 := by
  simpa only [perron_entry,Complex.conj_ofReal,ite_eq_right (S.mem_rest.mp h).1] using
    cross_character χ d

theorem Triple.mass (T : S.Triple χ ψ ξ) :
    (S.P.mass:ℂ) + (1/dualCodegree χ + 1/dualCodegree ψ + 1/dualCodegree ξ) = 1 := by
  have a := full_unit_column (id : R → R) Function.injective_id
    ((row_card S.rank).trans S.rank.symm) (o)
  simp only [id_eq,row_unit,ite_true] at a
  rw [T.full_sum,fp_codegree,S.other_codegree,← S.top] at a
  rw [ConjugatePair.mass,add_comm _ (1/S.P.hi)]
  push_cast
  exact a

end Frame

end CatLib.RankFive.Quadratic
