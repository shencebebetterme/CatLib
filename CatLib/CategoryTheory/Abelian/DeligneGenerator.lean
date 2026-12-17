/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:46:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGeneratorProbe
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.CategoryTheory.Abelian.GeneratorPairingSeparator

/-! # Exterior products of projective generators (EGNO 7.20.4)

A map from the exterior product of any pair into an object is determined by
its restrictions along maps from the two separators. Together with the
Deligne detection theorem this makes their exterior product a generator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t l
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]

namespace DeligneTensorProduct

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)

attribute [local instance] Abelian.hasFiniteBiproducts

section Separator

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- If there are no maps from the value at a separator to `Z`, then there
are no maps from the value at any object to `Z`. -/
theorem hom_eq_zero_of_separator (F : C ⥤ E) [F.Additive] [F.Linear k]
    [PreservesFiniteColimits F] {G : C} (sep : IsSeparator G) {Z : E}
    (h : ∀ f : F.obj G ⟶ Z, f = 0) (X : C) (f : F.obj X ⟶ Z) : f = 0 := by
  let b := Module.finBasis k (G ⟶ X)
  let p := biproduct.desc b
  have : Epi p := FiniteRightAdjoint.epi_basisDesc k G X sep
  apply (cancel_epi (F.map p)).mp
  apply FiniteRightAdjoint.mapBiproduct_ext F (fun _ : Fin (Module.finrank k (G ⟶ X)) => G)
  intro i
  rw [comp_zero, comp_zero]
  exact h _

end Separator

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    (G : C) (H : D) (a : IsSeparator G) (b : IsSeparator H)

include a b in
/-- The exterior product of separators detects zero objects. -/
theorem isZero_of_hom_from_generators {Z : E} (hz : ∀ f : (J).obj (G, H) ⟶ Z, f = 0) :
    IsZero Z := by
  apply T.isZero_of_hom_from_exterior
  intro P Q
  have first (X : C) (f : (J).obj (X, H) ⟶ Z) : f = 0 := by
    let F := Prod.sectL C H ⋙ J
    let : F.Additive := T.tensor.additiveLeft H
    let : F.Linear k := (T.tensor.property.1 H).2
    let : PreservesFiniteColimits F := (T.tensor.property.1 H).1
    exact hom_eq_zero_of_separator (k := k) F a hz X f
  let F := Prod.sectR P D ⋙ J
  let : F.Additive := T.tensor.additiveRight P
  let : F.Linear k := (T.tensor.property.2 P).2
  let : PreservesFiniteColimits F := (T.tensor.property.2 P).1
  exact hom_eq_zero_of_separator (k := k) F b (first P) Q

variable [Projective G] [Projective H] [EnoughProjectives E]

include a b in
/-- The exterior product of projective generators is a projective generator. -/
theorem isSeparator : IsSeparator ((J).obj (G, H)) := by
  have := T.projective G H
  apply (Preadditive.isSeparator_iff _).mpr
  intro X Y f test
  have hz : IsZero (Abelian.image f) := by
    apply T.isZero_of_hom_from_generators G H a b
    intro g
    let t := Projective.factorThru g (Abelian.factorThruImage f)
    have ht : t ≫ Abelian.factorThruImage f = g := Projective.factorThru_comp _ _
    apply (cancel_mono (Abelian.image.ι f)).mp
    rw [zero_comp, ← ht, Category.assoc, Abelian.image.fac]
    exact test t
  rw [← Abelian.image.fac f, hz.eq_zero_of_src (Abelian.image.ι f), comp_zero]

include a b in
/-- Hence every projective identity is a finite sum of composites through
this one exterior object. The two arrows in each term are left explicit. -/
theorem projective_identity_sum [∀ X : E, FiniteDimensional k ((J).obj (G, H) ⟶ X)]
    (P : E) [Projective P] :
    ∃ n : ℕ, ∃ i : Fin n → (P ⟶ (J).obj (G, H)), ∃ p : Fin n → ((J).obj (G, H) ⟶ P),
      ∑ j, i j ≫ p j = 𝟙 P :=
  GeneratorPairing.generatesProjectives_of_separator k (T.isSeparator G H a b)
    (fun _ _ => inferInstance) P

end DeligneTensorProduct
end CatLib
