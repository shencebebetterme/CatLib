/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:22:09 +08:00
-/
module

public import CatLib.TensorCategory.FiniteSubcategory
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal

/-! # The right exact reflector onto a topologizing subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open scoped ZeroObject
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]

/-- The inclusion of a topologizing subcategory has a left adjoint with epic unit. -/
def reflection : Σ F : M ⥤ P.FullSubcategory, Σ a : F ⊣ P.ι, PLift (∀ X, Epi (a.unit.app X)) := by
  let Z : P.FullSubcategory := ⟨0, P.prop_zero⟩
  choose Q q epi lifts using fun X : M =>
    exists_universal_quotient P (LocallyFinite.finite_length (k := k)) (Y := Z) (0 : X ⟶ 0)
  let e (X : M) (Y : P.FullSubcategory) : (Q X ⟶ Y) ≃ (X ⟶ P.ι.obj Y) :=
    Equiv.ofBijective (fun f => q X ≫ P.ι.map f) ⟨fun _ _ h =>
      P.ι.map_injective ((cancel_epi (q X)).mp h), fun f => by
        obtain ⟨g,h⟩ := lifts X Y f
        exact ⟨P.homMk g,h⟩⟩
  have nat (X : M) (Y Y' : P.FullSubcategory) (g : Y ⟶ Y') (f : Q X ⟶ Y) :
      e X Y' (f ≫ g) = e X Y f ≫ P.ι.map g := (assoc _ _ _).symm
  refine ⟨_,Adjunction.adjunctionOfEquivLeft e nat,⟨fun X => ?_⟩⟩
  change Epi (q X ≫ 𝟙 _)
  rw [comp_id]
  exact epi X

def tau : RightExactLinearFunctor k M M := by
  let F := (reflection k P).1
  let a : F ⊣ P.ι := (reflection k P).2.1
  let := a.isLeftAdjoint
  have : PreservesFiniteColimits P.ι := by
    have := P.preservesCokernels_ι
    exact Functor.preservesFiniteColimits_of_preservesCokernels _
  let (X : M) : Epi (a.unit.app X) := (reflection k P).2.2.down X
  refine ⟨F ⋙ P.ι,inferInstanceAs (PreservesFiniteColimits (F ⋙ P.ι)),⟨?_⟩⟩
  intro X Y f r
  apply (cancel_epi (a.unit.app X)).mp
  erw [← a.unit.naturality, Linear.comp_smul, ← a.unit.naturality]
  exact Linear.smul_comp X Y _ r f _

def quotient : 𝟙_ (RightExactLinearFunctor k M M) ⟶ tau k P :=
  ObjectProperty.homMk (reflection k P).2.1.unit

instance quotient_app_epi (X : M) : Epi ((quotient k P).hom.app X) :=
  (reflection k P).2.2.down X

theorem tau_mem (X : M) : P ((tau k P).obj.obj X) :=
  ((reflection k P).1.obj X).property

theorem factors {X Y : M} (hY : P Y) (f : X ⟶ Y) :
    ∃ g : (tau k P).obj.obj X ⟶ Y, (quotient k P).hom.app X ≫ g = f := by
  let a := (reflection k P).2.1
  obtain ⟨g,h⟩ := (a.homEquiv X ⟨Y,hY⟩).surjective f
  exact ⟨P.ι.map g,h⟩

theorem quotient_iso {X : M} (hX : P X) : IsIso ((quotient k P).hom.app X) := by
  obtain ⟨g,e⟩ := factors k P hX (𝟙 X)
  exact ⟨g,e,(cancel_epi ((quotient k P).hom.app X)).mp (by erw [← assoc,e,id_comp,comp_id])⟩

theorem fixed (X : M) : P X ↔ IsIso ((quotient k P).hom.app X) := by
  refine ⟨quotient_iso k P,fun h => ?_⟩
  exact P.prop_of_mono ((quotient k P).hom.app X) (tau_mem k P X)

end CatLib.ActionEnd
