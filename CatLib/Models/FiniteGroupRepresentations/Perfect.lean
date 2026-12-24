/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:05:55 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.LinearCharacter
public import Mathlib.GroupTheory.IsPerfect

/-! # Perfect groups and the degree-one multiplicity of the fusion ring

Liu–Palcoux–Wu, Proposition 8.10. More generally, the multiplicity
of dimension one in the type of the complex representation ring of
a finite group is exactly the order of its abelianization.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Any complex one-dimensional representation is a character line. -/
theorem exists_characterLine {G : Type} [Group G] (V : FDRep ℂ G)
    (one : Module.finrank ℂ V = 1) : ∃ χ : G →* ℂ, Nonempty (characterLine χ ≅ V) := by
  choose c hc hu using fun g => LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (V.ρ g)
  dsimp only at hc hu
  let χ : G →* ℂ := {
    toFun := c
    map_one' := (hu 1 1 (by rw [map_one,one_smul]; rfl)).symm
    map_mul' := fun g h => (hu _ (c g * c h) (by
      rw [map_mul,hc,hc]
      change (c g • (1 : Module.End ℂ V)) * (c h • (1 : Module.End ℂ V)) =
        (c g * c h) • (1 : Module.End ℂ V)
      rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_smul])).symm }
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one one
  refine ⟨χ,⟨Action.mkIso e.toFGModuleCatIso ?_⟩⟩
  intro g
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change e (c g • v) = V.ρ g (e v)
  rw [hc,map_smul]
  rfl

variable (G : Type) [Group G] [Finite G]

abbrev LineClasses (G : Type) [Group G] [Finite G] :=
  {i : SimpleClass (FDRep ℂ G) // fusionFPDim ℂ i.rep = 1}

attribute [local instance] characterLine_simple

def lineClass (χ : G →* ℂ) : LineClasses G := by
  refine ⟨SimpleClass.of (characterLine χ),?_⟩
  rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),fusionFPDim_eq_finrank]
  change (Module.finrank ℂ ℂ : ℝ) = 1
  simp

def lineClassesEquiv : (G →* ℂ) ≃ LineClasses G := by
  refine Equiv.ofBijective (lineClass G) ⟨?_,?_⟩
  · intro χ ψ h
    have a : SimpleClass.of (characterLine χ) = SimpleClass.of (characterLine ψ) :=
      congrArg Subtype.val h
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp a
    ext g
    simpa only [characterLine_character] using congrFun (FDRep.char_iso e) g
  rintro ⟨i,hi⟩
  rw [fusionFPDim_eq_finrank] at hi
  obtain ⟨χ,⟨e⟩⟩ := exists_characterLine i.rep (by exact_mod_cast hi)
  exact ⟨χ,Subtype.ext ((SimpleClass.of_eq_iff.mpr ⟨e⟩).trans i.of_rep)⟩

theorem lineClass_count : Nat.card (LineClasses G) = Nat.card (Abelianization G) := by
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  let := Fintype.ofFinite (Additive (Abelianization G))
  let e : (G →* ℂ) ≃ (Abelianization G →* ℂ) :=
    MonoidHom.toHomUnitsMulEquiv.toEquiv.trans
      (Abelianization.lift.trans MonoidHom.toHomUnitsMulEquiv.toEquiv.symm)
  rw [← Nat.card_congr (lineClassesEquiv G),Nat.card_congr e]
  change Nat.card (Multiplicative (Additive (Abelianization G)) →* ℂ) = _
  rw [← Nat.card_congr AddChar.toMonoidHomEquiv,Nat.card_eq_fintype_card,AddChar.card_eq]
  exact Nat.card_eq_fintype_card (α := Additive (Abelianization G)) |>.symm

theorem perfect_iff_lineClass_count :
    Group.IsPerfect G ↔ Nat.card (LineClasses G) = 1 := by
  rw [lineClass_count,Nat.card_eq_one_iff_unique,Group.isPerfect_def]
  exact ⟨fun h => ⟨QuotientGroup.subsingleton_iff.mpr h,⟨1⟩⟩,fun h =>
    QuotientGroup.subsingleton_iff.mp h.1⟩

end CatLib.FiniteGroupRepresentations
