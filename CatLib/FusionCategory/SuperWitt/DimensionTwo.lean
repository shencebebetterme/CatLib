/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:36:50 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Basic
public import CatLib.TensorCategory.Tannaka.DeligneClassification
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Symmetric fusion categories of dimension two

Deligne reconstruction gives a group of order two. With trivial parity
the category is Tannakian. Otherwise restriction along the isomorphism
of groups identifies the category with super vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Tannaka SuperVectorSpaces
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type) [Field k] [CharZero k] {G : Type} [Group G]

namespace Tannaka

/-- Trivial group parity recovers the usual symmetry. -/
theorem trivial_crossing (X Y : FDRep k G) :
    ((representationSymmetry k (1 : G) (by simp) (by simp)).braiding X Y).hom = (β_ X Y).hom := by
  let p := groupParity (FGModuleCat k) (1 : G) (by simp) (by simp)
  have e (W : FDRep k G) : p.app W = 𝟙 W := by
    apply Action.hom_ext
    exact congrArg End.asHom (map_one (Action.ρ W))
  change Parity.sign k (p.app X) (p.app Y) ≫ (β_ X Y).hom = _
  rw [e,e,Parity.sign,tensorHom_id,tensorHom_id,← MonoidalPreadditive.add_whiskerRight,
    Parity.even_add_odd,id_whiskerRight,Category.id_comp]

theorem trivial_symmetry :
    (representationSymmetry k (1 : G) (by simp) (by simp)).toBraidedCategory =
      (inferInstance : BraidedCategory (FDRep k G)) := by
  suffices ∀ a b : BraidedCategory (FDRep k G), a.braiding = b.braiding → a = b by
    exact this _ _ (funext fun X => funext fun Y => Iso.ext (trivial_crossing k X Y))
  rintro ⟨a,_⟩ ⟨b,_⟩ h
  change a = b at h
  subst b
  rfl

/-- Restrict along an isomorphism which sends the parity generator
to the chosen involution. -/
def parityEquivalence (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1)
    (e : ParityGroup.{0} ≃* G) (he : e generator = u) :
    letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
    LinearBraidedEquivalence k (FDRep k G) (SVec k) := by
  let F := Action.res (FGModuleCat k) e.toMonoidHom
  letI m : F.Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; rw [Iso.refl_hom,Iso.refl_hom,
      Category.comp_id,Category.id_comp]; rfl
    μIso_hom_natural_right := by intros; rw [Iso.refl_hom,Iso.refl_hom,
      Category.comp_id,Category.id_comp]; rfl
    associativity := by intros; simp; rfl
    left_unitality := by intros; simp; rfl
    right_unitality := by intros; simp; rfl }
  letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
  refine { equiv := Action.resEquiv (FGModuleCat k) e
           additive := inferInstanceAs F.Additive
           linear := inferInstanceAs (F.Linear k)
           braided := { m with braided := fun X Y => ?_ } }
  apply Action.hom_ext
  change 𝟙 _ ≫ (Parity.sign k (Action.ρ X u).asHom (Action.ρ Y u).asHom ≫ (β_ X.V Y.V).hom) =
    (Parity.sign k (Action.ρ X (e generator)).asHom (Action.ρ Y (e generator)).asHom ≫ (β_ X.V Y.V).hom) ≫ 𝟙 _
  rw [he,Category.id_comp,Category.comp_id]

end Tannaka

/-- The two alternatives in dimension two, with the actual braided
equivalence in the super case. -/
theorem tannakian_or_sVec_of_two [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C] (dim : fusionGlobalFPDim (C := C) k = 2) :
    IsTannakian k C ∨ Nonempty (LinearBraidedEquivalence k C (SVec k)) := by
  obtain ⟨G,g,fin,u,hu,sq,⟨E⟩⟩ := exists_super_rep_equivalence_over k C
  let := FiniteGroupRepresentations.rigid k G
  let := FusionCategory.ofExisting k (FDRep k G)
  have card : Nat.card G = 2 := by
    let : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
    have h := (fusionGlobalFPDim_equivalence k E.equiv).trans
      (FiniteGroupRepresentations.globalFPDim k G)
    exact_mod_cast h.symm.trans dim
  by_cases trivial : u = 1
  · subst u
    left
    apply (isTannakian_iff_exists_fdRep k C).mpr
    refine ⟨G,g,fin,?_⟩
    have E' := @Nonempty.intro _ E
    rw [trivial_symmetry] at E'
    exact E'
  · let e : ParityGroup.{0} ≃* G := mulEquivOfPrimeCardEq (by simp [ParityGroup,
      Nat.card_eq_fintype_card,ZMod.card]) card
    have he : e generator = u := by
      rcases eq_one_or_generator (e.symm u) with h | h
      · exact False.elim (trivial (by simpa using congrArg e h))
      · exact (congrArg e h.symm).trans (e.apply_symm_apply u)
    let : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
    exact Or.inr ⟨E.trans (parityEquivalence k u hu sq e he)⟩

end CatLib
