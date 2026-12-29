/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:16:58 +08:00
-/
module

public import CatLib.Classification.Modular.ToricAction
public import CatLib.FusionCategory.Finiteness.BraidedClasses

/-! # Marked and unmarked toric ribbons

A fixed toric braiding has four ribbon structures. Recording the two
dimension signs in electric, magnetic order distinguishes all four.
The exchange of the algebra classes transposes the signs, explaining
why exactly three rows occur in the pointed ribbon classification.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Toric
open CategoryTheory PointedBraiding BraidedAutEquivClass
open Label (toric)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (E : LinearBraidedEquivalence ℂ toric.Model C)

/-- The exponents of the two dimension signs, in electric, magnetic order. -/
def signs (r : RibbonStructure C) : ZMod 2 × ZMod 2 :=
  ((exists_root _ (toric.character_sq E r Klein.x)).choose,
    (exists_root _ (toric.character_sq E r Klein.y)).choose)

theorem signs_fst (r : RibbonStructure C) : root (signs E r).1 = toric.character E r Klein.x :=
  (exists_root _ (toric.character_sq E r Klein.x)).choose_spec

theorem signs_snd (r : RibbonStructure C) : root (signs E r).2 = toric.character E r Klein.y :=
  (exists_root _ (toric.character_sq E r Klein.y)).choose_spec

theorem signs_injective : Function.Injective (signs E) := by
  intro r s h
  have hx : toric.character E r Klein.x = toric.character E s Klein.x := by
    rw [← signs_fst, ← signs_fst, h]
  have hy : toric.character E r Klein.y = toric.character E s Klein.y := by
    rw [← signs_snd, ← signs_snd, h]
  rw [← one_smul (BraidedAutEquivClass ℂ C) r]
  let F : LinearBraidedEquivalence ℂ C C := .refl
  change of F • r = s
  rw [of_smul_ribbon_iff, TensorCategory.PreservesTwist, map_twist_iff_sign ℂ
    (toric.imageGroup E) r (toric.imageGroup E) s (toric.imageSelf E) (toric.imageSelf E)
    (MulEquiv.refl _) (fun _ => rfl) F (fun _ => ⟨Iso.refl _⟩)]
  change ∀ g, toric.character E s g = toric.character E r g
  intro g
  rcases Klein.cases g with rfl | rfl | rfl | rfl <;>
    simp [show Klein.z = Klein.x * Klein.y by decide +kernel, hx, hy]

theorem signs_exchange (r : RibbonStructure C) :
    signs E (of (exchange E) • r) = (signs E r).swap := by
  let s := of (exchange E) • r
  have h : ∀ g, toric.character E s (swap g) = toric.character E r g :=
    (map_twist_iff_sign ℂ (toric.imageGroup E) r (toric.imageGroup E) s
      (toric.imageSelf E) (toric.imageSelf E) swap isometry (exchange E)
      (exchange_line E)).mp (RibbonStructure.map_equivOfBraided _ _)
  apply Prod.ext <;> apply root_injective
  · change root (signs E s).1 = root (signs E r).2
    rw [signs_fst, signs_snd, ← h, swap_y]
  · change root (signs E s).2 = root (signs E r).1
    rw [signs_snd, signs_fst, ← h, swap_x]

/-- The three representatives in the existing signed metric-group table. -/
def ribbonLabel (i : Fin 3) : RibbonLabel := ⟨.kleinFour, 0, i⟩

@[instance_reducible] def ribbon (i : Fin 3) : RibbonStructure C :=
  RibbonStructure.equivOfBraided E.equiv (ribbonLabel i).ribbon

theorem signs_ribbon (i : Fin 3) :
    signs E (ribbon E i) = ![(0, 0), (0, 1), (1, 1)] i := by
  have h (g : Klein) : toric.character E (ribbon E i) g = (ribbonLabel i).sign g := by
    rw [← RibbonLabel.dimension]
    exact (map_twist_iff_sign ℂ toric.groupOfSimples (ribbonLabel i).ribbon
      (toric.imageGroup E) (ribbon E i) toric.self (toric.imageSelf E) (MulEquiv.refl _)
      (fun _ => rfl) E (fun _ => ⟨Iso.refl _⟩)).mp
        (RibbonStructure.map_equivOfBraided E.equiv _) g
  have eq (j : Fin 3) :
      let t := Shape.kleinFour.representative ⟨0, j⟩
      (t.sign Klein.x, t.sign Klein.y) = ![(0, 0), (0, 1), (1, 1)] j := by
    revert j
    decide +kernel
  rw [← eq]
  apply Prod.ext <;> apply root_injective
  · rw [signs_fst, h]
    rfl
  · rw [signs_snd, h]
    rfl

theorem signs_surjective : Function.Surjective (signs E) := by
  intro t
  have cases : ∀ u : ZMod 2 × ZMod 2,
      u = (0, 0) ∨ u = (0, 1) ∨ u = (1, 1) ∨ u = (1, 0) := by decide +kernel
  rcases cases t with rfl | rfl | rfl | rfl
  · exact ⟨ribbon E 0, signs_ribbon E 0⟩
  · exact ⟨ribbon E 1, signs_ribbon E 1⟩
  · exact ⟨ribbon E 2, signs_ribbon E 2⟩
  · exact ⟨of (exchange E) • ribbon E 1,
      (signs_exchange E _).trans (congrArg Prod.swap (signs_ribbon E 1))⟩

def signsEquiv : RibbonStructure C ≃ ZMod 2 × ZMod 2 :=
  Equiv.ofBijective _ ⟨signs_injective E, signs_surjective E⟩

include E in
theorem card_ribbon_structures : Nat.card (RibbonStructure C) = 4 :=
  (Nat.card_congr (signsEquiv E)).trans (by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card])

theorem ribbon_orbit (r s : RibbonStructure C) :
    s ∈ MulAction.orbit (BraidedAutEquivClass ℂ C) r ↔
      signs E s = signs E r ∨ signs E s = (signs E r).swap := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rcases auto_cases E a with rfl | rfl
    · exact Or.inl (by rw [one_smul])
    exact Or.inr (signs_exchange E _)
  · rintro (h | h)
    · exact ⟨1, (one_smul _ _).trans (signs_injective E h.symm)⟩
    exact ⟨of (exchange E), signs_injective E ((signs_exchange E _).trans h.symm)⟩

theorem exchange_preserves_ribbon (i : Fin 3) :
    TensorCategory.PreservesTwist (exchange E).equiv.functor
      (ribbon E i).θ (ribbon E i).θ ↔ i ≠ 1 := by
  rw [exchange_preserves_iff, ← signs_fst, ← signs_snd, root_injective.eq_iff, signs_ribbon]
  revert i
  decide +kernel

/-- There are three orbits of the four actual ribbon structures. -/
def ribbonOrbitEquiv :
    Fin 3 ≃ MulAction.orbitRel.Quotient (BraidedAutEquivClass ℂ C) (RibbonStructure C) := by
  refine Equiv.ofBijective (fun i => Quotient.mk _ (ribbon E i)) ⟨?_, ?_⟩
  · intro i j
    rw [Quotient.eq, MulAction.orbitRel_apply, ribbon_orbit E, signs_ribbon, signs_ribbon]
    revert i j
    decide +kernel
  · intro q
    refine Quotient.inductionOn q ?_
    intro r
    have cover : ∀ p : ZMod 2 × ZMod 2, ∃ i : Fin 3,
        ![(0, 0), (0, 1), (1, 1)] i = p ∨ ![(0, 0), (0, 1), (1, 1)] i = p.swap := by
      decide +kernel
    obtain ⟨i, h⟩ := cover (signs E r)
    refine ⟨i, ?_⟩
    rw [Quotient.eq, MulAction.orbitRel_apply, ribbon_orbit E, signs_ribbon]
    exact h

theorem electric_trivial_iff (r : RibbonStructure C) :
    (electric E).TrivialTwist r ↔ (signs E r).1 = 0 := by
  rw [electric, toric.etale_trivial_iff]
  change toric.character E r Klein.x = 1 ↔ _
  rw [← signs_fst, ← root_zero (n := 2), root_injective.eq_iff]

theorem magnetic_trivial_iff (r : RibbonStructure C) :
    (magnetic E).TrivialTwist r ↔ (signs E r).2 = 0 := by
  rw [magnetic, toric.etale_trivial_iff]
  change toric.character E r Klein.y = 1 ↔ _
  rw [← signs_snd, ← root_zero (n := 2), root_injective.eq_iff]

theorem mixed_iff (r : RibbonStructure C) :
    (ribbonLabel 1).ribbon.EquivalentOver ℂ r ↔
      ∃ F : LinearBraidedEquivalence ℂ toric.Model C,
        toric.character F r Klein.x ≠ toric.character F r Klein.y := by
  constructor
  · rintro ⟨F, t⟩
    have eq : ribbon F 1 = r := (RibbonStructure.equivOfBraided_eq_iff _ _ _).mpr t
    refine ⟨F, ?_⟩
    rw [← eq]
    exact fun h => ((exchange_preserves_ribbon F 1).mp ((exchange_preserves_iff F _).mpr h)) rfl
  · rintro ⟨F, h⟩
    rw [← signs_fst, ← signs_snd, Ne, root_injective.eq_iff] at h
    have cases : ∀ p : ZMod 2 × ZMod 2, p.1 ≠ p.2 →
        p = (0, 1) ∨ p = (1, 0) := by decide +kernel
    have a : (ribbonLabel 1).ribbon.EquivalentOver ℂ (ribbon F 1) :=
      ⟨F, RibbonStructure.map_equivOfBraided _ _⟩
    rcases cases _ h with w | w
    · rwa [← signs_injective F (show signs F (ribbon F 1) = signs F r from
        (signs_ribbon F 1).trans w.symm)]
    · apply a.trans
      exact ⟨exchange F, (of_smul_ribbon_iff _ _ _).mp
        (signs_injective F ((signs_exchange F _).trans
          ((congrArg Prod.swap (signs_ribbon F 1)).trans w.symm)))⟩

end CatLib.LowRankPointed.Toric
