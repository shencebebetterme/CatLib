/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:14 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ClassProducts
public import CatLib.FusionCategory.Codegree.BraidedRows

/-! # Rank and conjugacy classes of a finite group

The regular class sum separates conjugacy classes by irreducible
characters. Evaluation therefore identifies the characters of the
representation ring with conjugacy classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory GrothendieckRing FiniteGroupCharacter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {G : Type} [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]
local notation "K" => GrothendieckRing (FDRep ℂ G)

theorem class_eq_of_characters {g h : G}
    (same : ∀ i : SimpleClass (FDRep ℂ G), i.rep.character g = i.rep.character h) :
    ConjClasses.mk g = ConjClasses.mk h := by
  by_contra ne
  have no : h ∉ members g := fun mem => ne (Finset.mem_filter.mp mem).2.symm
  have a := regular_class_sum h⁻¹ g
  have b := regular_class_sum h⁻¹ h
  rw [inv_inv,ite_eq_right no] at a
  have z := (mul_eq_zero.mp a).resolve_left (Nat.cast_ne_zero.mpr (members_pos g).ne')
  simp only [same] at z
  rw [inv_inv,ite_eq_left (mem_members h),z,mul_zero] at b
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne' b.symm

theorem evaluation_eq_iff (g h : G) :
    evaluation g = evaluation h ↔ ConjClasses.mk g = ConjClasses.mk h := by
  constructor
  · intro eq
    apply class_eq_of_characters
    intro i
    rw [← evaluation_of,eq,evaluation_of]
  · intro eq
    apply RingHom.ext
    intro x
    induction x using GrothendieckRing.induction_on with
    | neg_one => simp
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,hx,hy]
    | of X =>
      rw [evaluation_of,evaluation_of]
      exact character_of_class_eq (X.ρ : Representation ℂ G X) eq

/-- Choose a representative only to define evaluation. The resulting
character is independent of the representative. -/
def classEquivCharacters : ConjClasses G ≃ (K →+* ℂ) := by
  let repr : ConjClasses G → G := Function.surjInv ConjClasses.mk_surjective
  have back (c : ConjClasses G) : ConjClasses.mk (repr c) = c :=
    Function.surjInv_eq ConjClasses.mk_surjective c
  refine Equiv.ofBijective (fun c => evaluation (repr c)) ⟨?_,?_⟩
  · intro c d eq
    exact (back c).symm.trans (((evaluation_eq_iff _ _).mp eq).trans (back d))
  · intro χ
    obtain ⟨g,rfl⟩ := evaluation_surjective χ
    exact ⟨ConjClasses.mk g,(evaluation_eq_iff _ _).mpr (back _)⟩

omit [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))] in
theorem rank_eq_classNumber (G : Type) [Group G] [Finite G] :
    Nat.card (SimpleClass (FDRep ℂ G)) = Nat.card (ConjClasses G) := by
  let := Fintype.ofFinite G
  let := SimpleClass.fintype ℂ (FDRep ℂ G)
  obtain ⟨χ,hχ⟩ := Codegree.braided_rows (C := FDRep ℂ G)
  exact Nat.card_congr ((Equiv.ofBijective χ hχ).trans classEquivCharacters.symm)

end CatLib.FiniteGroupRepresentations
