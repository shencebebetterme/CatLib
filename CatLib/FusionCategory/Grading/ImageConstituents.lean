/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:42:11 +08:00
-/
module

public import CatLib.FusionCategory.Grading.AmbientConstituents
public import CatLib.FusionCategory.Grading.TensorConstituents
public import CatLib.FusionCategory.Pointed.DiagonalQuotient
public import CatLib.FusionCategory.EssentialImage

/-! # Simple supports of tensor images and diagonal quotient blocks -/

@[expose] public section
noncomputable section
namespace CatLib.TensorConstituents
open CategoryTheory MonoidalCategory Limits BlockMorita
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

section Functor
variable {D : Type*} [Category* D] [FusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal]

theorem iso_of_invertible {i : SimpleClass C} {x : SimpleClass D}
    (r : (ofFunctor k F).occurs i x) (hi : IsTensorInvertible i.rep) :
    Nonempty (x.rep ≅ F.obj i.rep) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let := (hi.map F).simple
  change ∃ f : x.rep ⟶ F.obj i.rep, f ≠ 0 at r
  obtain ⟨f, hf⟩ := r
  let := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

theorem invertible_of_occurs {i : SimpleClass C} {x : SimpleClass D}
    (r : (ofFunctor k F).occurs i x) (hi : IsTensorInvertible i.rep) : IsTensorInvertible x.rep :=
  (hi.map F).of_iso (iso_of_invertible k F r hi).some.symm

/-- For a fully faithful functor the resulting support is exactly the
essential image, on arbitrary objects. -/
theorem image_top_eq [F.Linear k] [F.Full] [F.Faithful] :
    (ofFunctor k F).image ⊤ = F.essImage := by
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  funext X
  apply propext
  rw [← FusionImage.property k F ff]
  constructor
  · intro h j f
    obtain ⟨i,_,a,ha⟩ := h j f
    exact FusionImage.constituent k F ff a ha
  · intro h j f
    obtain ⟨Y,⟨e⟩⟩ := h j f
    have nz : e.inv ≠ 0 := fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z)
    obtain ⟨i,g,_⟩ := exists_simple_source k F nz
    exact ⟨i,trivial,g⟩

theorem image_top_equivalence [F.Linear k] [F.IsEquivalence] :
    (ofFunctor k F).image ⊤ = ⊤ := by
  rw [image_top_eq]
  exact top_unique fun X _ => ⟨F.objPreimage X,⟨F.objObjPreimageIso X⟩⟩

end Functor

section Quotient
variable {D : Type*} [Category* D] [MultifusionCategory k D]
    {U : D} [Simple U] (p : Retract U (𝟙_ D)) (F : C ⥤ D) [F.Additive] [F.Monoidal]
attribute [local instance] blockFusion

/-- The relation defined by the constituents of F which belong to the
diagonal block at U. The inclusion of that block has unit U. -/
def diagonal : TensorConstituents k C (Block p p) :=
  ambient k F (block p p).ι (fun X _ => simple_diagonal_obj k p X) p
    (fun _ _ => Iso.refl _)

/-- In a quotient, each diagonal simple occurs in some simple image. -/
theorem diagonal_surjective (dom : IsDominant F) :
    ∀ j, ∃ i, (diagonal k p F).occurs i j := by
  intro j
  let := simple_diagonal_obj k p j.rep
  exact IsDominant.exists_simple_map_of_semisimple (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) F dom j.rep.obj

/-- The diagonal components of a quotient of a nilpotent fusion category
are nilpotent. -/
theorem nilpotent_diagonal (dom : IsDominant F) (nil : IsNilpotentFusion C) :
    IsNilpotentFusion (Block p p) :=
  (diagonal k p F).nilpotent (diagonal_surjective k p F dom) nil

end Quotient
end CatLib.TensorConstituents
