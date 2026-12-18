/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:19:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Projection
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-! # Conservativity on the two sides of a coalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
section
open ComonObj
variable {A : Type w} [Category.{r} A] [MonoidalCategory A] [TensorExact A]
attribute [local instance] TensorExact.left TensorExact.right
variable (B : A) [ComonObj B]

/-- The descent cofork of a transitive coalgebra (Proposition 1.4). -/
theorem transitive_cofork [HasReflexiveCoequalizers A] [(tensorLeft B).ReflectsIsomorphisms] :
    ReflexiveQuotient (ε[B] ▷ B ≫ (λ_ B).hom) (B ◁ ε[B] ≫ (ρ_ B).hom) ε[B] := by
  let f := ε[B] ▷ B ≫ (λ_ B).hom
  let g := B ◁ ε[B] ≫ (ρ_ B).hom
  have e : f ≫ ε[B] = g ≫ ε[B] := by
    dsimp only [f,g]
    rw [Category.assoc,Category.assoc,← leftUnitor_naturality,← rightUnitor_naturality,
      whisker_exchange_assoc,unitors_equal]
  have ef : Δ[B] ≫ f = 𝟙 _ := by simp [f]
  have eg : Δ[B] ≫ g = 𝟙 _ := by simp [g]
  let := IsReflexivePair.mk' Δ[B] ef eg
  let := reflectsColimit_of_reflectsIsomorphisms (parallelPair f g) (tensorLeft B)
  have l : ReflexiveQuotient (B ◁ f) (B ◁ g) (B ◁ ε[B]) := by
    let := IsReflexivePair.mk' (B ◁ Δ[B])
      (show B ◁ Δ[B] ≫ B ◁ f = 𝟙 _ by rw [← whiskerLeft_comp,ef,whiskerLeft_id])
      (show B ◁ Δ[B] ≫ B ◁ g = 𝟙 _ by rw [← whiskerLeft_comp,eg,whiskerLeft_id])
    refine .split ((ρ_ B).hom ≫ Δ[B]) (Δ[B] ▷ B ≫ (α_ B B B).hom) ?_ ?_ ?_ ?_
    · rw [← whiskerLeft_comp,← whiskerLeft_comp,e]
    · simp
    · dsimp only [f]
      rw [Category.assoc,whiskerLeft_comp,← associator_naturality_middle_assoc,triangle,
        ← comp_whiskerRight,← comp_whiskerRight,comul_counit_assoc,Iso.inv_hom_id,id_whiskerRight]
    · dsimp only [g]
      rw [Category.assoc,whiskerLeft_comp,← associator_naturality_right_assoc,
        ← rightUnitor_tensor_hom,← whisker_exchange_assoc,rightUnitor_naturality]
  exact ⟨inferInstanceAs (IsReflexivePair f g),e,
    ⟨isColimitOfIsColimitCoforkMap (tensorLeft B) e l.colimit.some⟩⟩

theorem transitive_right [HasReflexiveCoequalizers A] [(tensorLeft B).ReflectsIsomorphisms] :
    (tensorRight B).ReflectsIsomorphisms where
  reflects {X Y} f h := by
    change IsIso (f ▷ B) at h
    have e : IsIso (f ▷ (B ⊗ B)) := by
      rw [← isIso_comp_left_iff (α_ X B B).hom _,← associator_naturality_left]
      infer_instance
    have q := transitive_cofork B
    have s : IsIso (f ▷ 𝟙_ A) := by
      apply (q.map (tensorLeft X)).iso (q.map (tensorLeft Y)) (f ▷ (B ⊗ B)) (f ▷ B)
      · exact (whisker_exchange f _).symm
      · exact (whisker_exchange f _).symm
      · exact whisker_exchange f _
    rw [← isIso_comp_left_iff (ρ_ X).hom _,← rightUnitor_naturality]
    infer_instance

end

open Functor.OplaxMonoidal
variable [∀ i, MonoidalCategory (C i)] [T.Comonoidal]
variable [T.Exact] [∀ i, TensorExact (C i)]

theorem Transitive.right {T : Polyad C} [T.Comonoidal] [T.Exact]
    (t : T.Transitive) (a : j ⟶ i) :
    (tensorRight ((T.F a).obj (𝟙_ (C j)))).ReflectsIsomorphisms := by
  let := Exact.has (T := T) i
  let := t a
  let := ComonObj.instTensorUnit (C j)
  let := Functor.obj.instComonObj (𝟙_ (C j)) (T.F a)
  exact transitive_right _

end CatLib.Polyad
