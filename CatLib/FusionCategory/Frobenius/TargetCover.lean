/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:21:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TargetRigid
public import CatLib.FusionCategory.Frobenius.GeneratorCovers

/-! # One marked object covers all simple targets -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


open scoped CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E] [Fintype (SimpleClass C)]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)

namespace TargetTags

variable (P : TargetTags ℂ E)
    (g : P.Tag (T.tensor.obj.obj ((centralGenerator C).1, mop (centralGenerator C).1)))

theorem covers_simple (X : P.Obj) [Simple X] :
    ∃ (q : P.word g ⟶ X) (i : X ⟶ P.word g), i ≫ q = 𝟙 X := by
  let : Simple (P.eval.obj X) := simple_obj P.eval X
  obtain ⟨q,i,h⟩ := simple_generator_cover T (P.eval.obj X)
  exact ⟨InducedCategory.homMk q,InducedCategory.homMk i,InducedCategory.hom_ext h⟩

theorem covers : ∃ u : ∀ j : SimpleClass P.Obj, P.word g ⟶ j.rep, ∀ j, Epi (u j) := by
  choose q i h using fun j : SimpleClass P.Obj => covers_simple T P g j.rep
  exact ⟨q,fun j => epi_of_epi_fac (h j)⟩

include g in
theorem retract {p : PivotalStructure P.Obj} {s : WordNormBounds p P.Word}
    (hs : s.HasWordSums) (X : P.Obj) :
    ∃ W, P.Word W ∧ ∃ q : W ⟶ X, ∃ i : X ⟶ W, i ≫ q = 𝟙 X := by
  obtain ⟨n, v, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) X).exists_rep_decomposition
  let F := fun j ↦ (v j).rep
  let A := fun _ : Fin n ↦ P.word g
  obtain ⟨W,hw,d,_,_⟩ := hs A (fun _ => word_mem P g)
  choose q i hi using fun j ↦ covers_simple T P g (v j).rep
  let p := biproduct.map (f := A) (g := F) q
  let u := biproduct.map (f := F) (g := A) i
  have hu : u ≫ p = 𝟙 (⨁ F) := by
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, Category.id_comp, show p = biproduct.map q from rfl,
      biproduct.map_π, ← Category.assoc, show u = biproduct.map i from rfl, biproduct.map_π,
      Category.assoc, hi, Category.comp_id]
  exact ⟨W,hw,d.hom ≫ p ≫ e.inv,e.hom ≫ u ≫ d.inv, by
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [← Category.assoc u,hu,Category.id_comp,Iso.hom_inv_id]⟩

end TargetTags
end CatLib.Frobenius
