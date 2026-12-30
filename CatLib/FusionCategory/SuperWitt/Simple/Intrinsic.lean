/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:09:41 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Factors

/-! # Intrinsic s-simplicity and the order-two subgroup of the super-Witt group -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- The subgroup sW₂ of Davydov–Nikshych–Ostrik, Proposition 5.18. -/
def orderTwo : AddSubgroup (SuperWittGroup ℂ) :=
  AddSubgroup.closure {x | ∃ Y : Model ℂ, IsCompletelyAnisotropic ℂ Y.C ∧
    SSimple (⊤ : ClosedSimpleClasses ℂ Y.C) ∧ addOrderOf (classOf Y) = 2 ∧ classOf Y = x}

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}

theorem piece_simple (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) (a : SSimple S) :
    SSimple (⊤ : ClosedSimpleClasses ℂ (piece X S a.center nt).C) := by
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  let := SimpleClass.fintype ℂ S.Category
  change SSimple (⊤ : ClosedSimpleClasses ℂ S.Category)
  refine ⟨le_top,?_,?_⟩
  · intro h
    apply a.nonpointed
    intro i hi
    let U : S.Category := ⟨i.rep,(S.simple_rep _).mpr hi⟩
    let : S.property.ι.PreservesMonomorphisms :=
      S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
    let : Simple (S.property.ι.obj U) := inferInstanceAs (Simple i.rep)
    let : Simple U := S.property.ι.simple_of_simple_obj U
    have p : IsTensorInvertible (SimpleClass.of U).rep := h (x:=SimpleClass.of U) trivial
    exact (p.of_iso (SimpleClass.repOfIso U)).map S.property.ι
  intro D inc _
  let F := D.property.ι ⋙ S.property.ι
  let ff := D.property.fullyFaithfulι.comp S.property.fullyFaithfulι
  let R := FusionImage.classes ℂ F ff
  have test (U : S.Category) : R.property U.obj ↔ D.property U := by
    rw [FusionImage.property]
    constructor
    · rintro ⟨V,⟨e⟩⟩
      exact D.property.prop_of_iso (S.property.isoMk e) V.property
    exact fun h => ⟨⟨U,h⟩,⟨Iso.refl _⟩⟩
  have cen (U : S.Category) : (E).property U.obj ↔
      (⊤ : ClosedSimpleClasses ℂ S.Category).centralizer.property U := by
    rw [centralizer,centralizerClasses_property,property_top,centralizer,
      centralizerClasses_property,property_top]
    constructor
    · exact fun h V _ => (centralizes_map_iff S.property.ι _ _).mp (h V.obj trivial)
    intro h
    have m : (S ⊓ S.centralizer).property U.obj := by
      rw [property_inf,centralizer,centralizerClasses_property]
      exact ⟨U.property,fun V hv =>
        (centralizes_map_iff S.property.ι _ _).mpr (h ⟨V,hv⟩ trivial)⟩
    rw [meet X a.center nt,centralizer,centralizerClasses_property,property_top] at m
    exact m
  have lower : E ≤ R := by
    apply (property_le_iff ..).mp
    intro V h
    let U : S.Category := ⟨V,(property_le_iff ..).mpr a.center _ h⟩
    exact (test U).mpr ((property_le_iff ..).mpr inc U ((cen U).mp h))
  have upper : R ≤ S := by
    apply (property_le_iff ..).mp
    intro V h
    obtain ⟨W,⟨e⟩⟩ := (FusionImage.property ℂ F ff V).mp h
    exact S.property.prop_of_iso e W.obj.property
  rcases a.simple R lower upper with eq|eq
  · left
    refine le_antisymm ((property_le_iff ..).mp fun U h => (cen U).mp ?_) inc
    rw [← eq]
    exact (test U).mpr h
  right
  apply top_unique
  refine (property_le_iff ..).mp fun U _ => (test U).mp ?_
  rw [eq]
  exact U.property

theorem mem_orderTwo (an : IsCompletelyAnisotropic ℂ X.C) (a : SSimple S)
    (h : pieceClass X (no_tannakian X an) S = -pieceClass X (no_tannakian X an) S) : pieceClass X (no_tannakian X an) S ∈ orderTwo := by
  by_cases z : pieceClass X (no_tannakian X an) S = 0
  · exact z.symm ▸ orderTwo.zero_mem
  have o : addOrderOf (pieceClass X (no_tannakian X an) S) = 2 :=
    addOrderOf_eq_prime (by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact h.symm) z
  rw [pieceClass_eq X (no_tannakian X an) a.center] at o ⊢
  exact AddSubgroup.subset_closure ⟨_,piece_anisotropic X a.center an,piece_simple X (no_tannakian X an) a,o,rfl⟩

end CatLib.SuperWitt
