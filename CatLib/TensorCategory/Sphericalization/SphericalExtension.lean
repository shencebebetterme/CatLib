/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.TensorCategory.Sphericalization.SphericalLifts

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib

export CatLib.FusionCenter
  (exists_rep_decomposition hom_ext_from_simple exists_simple_extension_component
   exists_natIso_extending_simples)

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

instance doubleDualLinear : (doubleDual C).Linear ℂ where
  map_smul f r := doubleDual_map_smul r f

instance doubleDualAdditive : (doubleDual C).Additive where
  map_add := by
    intro X Y f g
    have hadd {A B : C} (a b : A ⟶ B) : (a + b)ᘁ = aᘁ + bᘁ := by
      simp [rightAdjointMate,
        Preadditive.add_comp, Preadditive.comp_add]
    exact (congrArg rightAdjointMate (hadd f g)).trans (hadd _ _)

/-- A prescribed sign over each simple class extends naturally to every object.
The square of the extension equals the prescribed fourth-duality isomorphism throughout C. -/
theorem exists_natIso_doubleDual_of_lifts (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C)
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep)) :
    ∃ p : 𝟭 C ≅ doubleDual C, (∀ i, p.hom.app i.rep = (s i).1.hom) ∧
      ∀ X, p.hom.app X ≫ (doubleDual C).map (p.hom.app X) = δ.hom.app X := by
  let F := doubleDual C
  obtain ⟨p, hp⟩ := exists_natIso_extending_simples ℂ (F := doubleDual C) (fun i => (s i).1)
  refine ⟨p, hp, fun X => ?_⟩
  apply hom_ext_from_simple ℂ
  intro i a
  have hn : a ≫ p.hom.app X = p.hom.app i.rep ≫ F.map a := p.hom.naturality a
  calc
    _ = p.hom.app i.rep ≫ F.map a ≫ F.map (p.hom.app X) := by
      rw [← Category.assoc, hn, Category.assoc]
    _ = p.hom.app i.rep ≫ F.map (p.hom.app i.rep) ≫ F.map (F.map a) := by
      rw [← F.map_comp, hn, F.map_comp]
    _ = δ.hom.app i.rep ≫ F.map (F.map a) := by
      rw [← Category.assoc, hp]; exact (s i).2 =≫ _
    _ = _ := (δ.hom.naturality a).symm

end CatLib
