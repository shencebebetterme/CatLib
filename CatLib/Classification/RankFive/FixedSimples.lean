/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:41 +08:00
-/
module

public import CatLib.Classification.RankFive.FixedRows

/-! # Fixed noninvertibles for prime-order groups at rank five

This proves Lemma 7.1 of S. Palcoux, hexagon 2611.00986v3,
p. 14, for the positive spherical conjugate. Only pseudo-unitarity is
assumed. Rank five supplies commutativity of the Grothendieck ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "u" => fusionUnitClass (C := C) ℂ
open FusionCenter FusionCenter.Restriction InducedUnit CharacterProjector Codegree
open GrothendieckRing Finset
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500

local notation "L" => SimpleClass (Center C)
local notation "A" => inducedUnitSupport (C := C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => fusionGlobalFPDim (C := C) ℂ
set_option quotPrecheck false
local notation "S" => Finset.univ.filter (invertibles ℂ C).mem

include rank

/-- At rank five, when a prime-order group of invertibles fixes every
noninvertible simple, their positive dimensions are multiples of that
prime. In particular the entire fusion category is integral. -/
theorem integral_of_fixed_prime (pu : IsPseudoUnitary C) {p : ℕ} (prime : p.Prime)
    (unitOrder : Nat.card (Skeleton C)ˣ = p)
    (fix : ∀ i : I, ¬ IsTensorInvertible i.rep → (P) ≤ leftStabilizer ℂ i.rep) :
    IsIntegralFusion (C := C) ℂ ∧ ∀ x : I, ¬ IsTensorInvertible x.rep →
      ∃ n : ℕ, fusionFPDim ℂ x.rep = (p : ℝ) * n := by
  have mult (x : I) (nx : ¬ IsTensorInvertible x.rep) :
      ∃ n : ℕ, fusionFPDim ℂ x.rep = (p : ℝ) * n := by
    have card : (S).card = p := by
      rw [← Fintype.card_subtype,pointed_order,unitOrder]
    have small : p = 2 ∨ p = 3 := by
      have le : (S) ⊆ univ.erase x := fun j hj => mem_erase.mpr
        ⟨fun e => nx (e ▸ (show IsTensorInvertible j.rep from (mem_filter.mp hj).2)),mem_univ j⟩
      have lt := card_le_card le
      rw [card,card_erase_of_mem (mem_univ x),card_univ,rank] at lt
      have low := prime.two_le
      have bad : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ prime)
      omega
    let := SimpleClass.fintype ℂ (Center C)
    obtain ⟨π,hs,hp⟩ := pu.existsUnique_positivePivot.exists
    let χ := rowEquiv rank
    have sv := card_pointedRows fix x nx χ χ.injective
    rw [card] at sv
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ.filter fun i => PointedRow (χ i)).card by omega)
    obtain ⟨m,hm⟩ := character_constituent_lines π hs χ χ.injective
    let a := Equiv.ofBijective m ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨m.injective,by rw [Fintype.card_coe,Fixed.support_card rank π,rank]⟩)
    have dim (i : I) : (fusionFPDim ℂ (a i).val.rep.1 : ℂ) = (D : ℂ) / dualCodegree (χ i) := by
      rw [show a i = m i from rfl]
      simpa only [hp,π.fpDim_of_simples hp,fusionGlobalFPDim_eq_sum,Complex.ofReal_sum,
        Complex.ofReal_pow] using (hm i).1
    exact ⟨_,Fixed.pointed_multiplicity rank unitOrder fix π hs hp small x nx χ a dim
      (fun i => (hm i).2.1) k (mem_filter.mp hk).2⟩
  refine ⟨?_,mult⟩
  have all (i : I) : ∃ n : ℤ, fusionFPDim ℂ i.rep = n := by
    by_cases inv : IsTensorInvertible i.rep
    · exact ⟨1,by rw [fusionFPDim_rep_of_invertible ℂ i inv,Int.cast_one]⟩
    obtain ⟨n,e⟩ := mult i inv
    exact ⟨(p : ℤ) * n,by simpa using e⟩
  choose n hn using all
  intro X
  exact ⟨∑ i : I, (Module.finrank ℂ (i.rep ⟶ X) : ℤ) * n i,
    by rw [fusionFPDim_sum_simples]; simp [hn]⟩

end CatLib.RankFive
