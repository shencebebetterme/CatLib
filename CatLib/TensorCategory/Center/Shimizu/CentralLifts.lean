/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Functors from a Deligne square into the centre, from their values on pairs of objects.
-/
public import CatLib.TensorCategory.Module.Dual.DeligneSlices
public import CatLib.TensorCategory.Center.Shimizu.CentreExact
public import CatLib.TensorCategory.Centralizer
public import CatLib.TensorCategory.Center.Fusion.Embedding

@[expose] public section
/-! # The two lifts of a braided category to its centre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Universal

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A right exact bilinear functor into an abelian category factors through a Deligne tensor
product by a right exact linear functor. -/
theorem IsDeligneTensorProduct.exists_postcomp_iso {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F : M ⥤ N ⥤ L}
    (hF : IsRightExactBilinear k F) :
    ∃ G : P ⥤ L, IsRightExactLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N P L).obj G ≅ F) := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  exact ⟨(Φ.objPreimage ⟨F, hF⟩).obj, (Φ.objPreimage ⟨F, hF⟩).property,
    ⟨(rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso ⟨F, hF⟩)⟩⟩

end Universal

section Bilinear

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A functor into the centre is right exact linear when its composite with the forgetful
functor is. -/
theorem isRightExactLinear_of_comp_forget {D : Type max u v} [Category.{v} D] [Preadditive D]
    [Linear k D] (K : D ⥤ DrinfeldCenter C) [(K ⋙ DrinfeldCenter.forget C).Additive]
    [(K ⋙ DrinfeldCenter.forget C).Linear k]
    [PreservesFiniteColimits (K ⋙ DrinfeldCenter.forget C)] : IsRightExactLinear k K := by
  obtain ⟨⟨a, ha⟩, -, hcol⟩ := DrinfeldCenter.exists_abelian_and_exact_forget C
  have : HasFiniteColimits (DrinfeldCenter C) := Abelian.hasFiniteColimits
  refine ⟨⟨fun {X Y f g} => (DrinfeldCenter.forget C).map_injective ?_⟩,
    ⟨fun {X Y} f r => (DrinfeldCenter.forget C).map_injective ?_⟩, ⟨fun J _ _ => ?_⟩⟩
  · exact (K ⋙ DrinfeldCenter.forget C).map_add
  · exact (K ⋙ DrinfeldCenter.forget C).map_smul r f
  · have : ReflectsColimitsOfShape J (DrinfeldCenter.forget C) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves K (DrinfeldCenter.forget C)

end Bilinear

section Lifts

variable {k : Type w} [Field k] {C : Type (v + 1)} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- The product of the two lifts is right exact linear in each variable. -/
theorem isRightExactBilinear_centralLifts :
    IsRightExactBilinear k (DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
      (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
        (DrinfeldCenter.ofReverseBraided C)) := by
  have h := isRightExactBilinear_curriedTensor_of_rigid k C ⟨inferInstance⟩
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · let e : (DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
        (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
          (DrinfeldCenter.ofReverseBraided C)).obj X ⋙ DrinfeldCenter.forget C ≅
        (curriedTensor C).obj X :=
      NatIso.ofComponents (fun Y => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨_, _, _⟩ := (h.1 X).of_iso e.symm
    exact isRightExactLinear_of_comp_forget _
  · let e : (DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
        (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
          (DrinfeldCenter.ofReverseBraided C)).flip.obj Y ⋙ DrinfeldCenter.forget C ≅
        (curriedTensor C).flip.obj Y :=
      NatIso.ofComponents (fun X => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨_, _, _⟩ := (h.2 Y).of_iso e.symm
    exact isRightExactLinear_of_comp_forget _

end Lifts

section Transparent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

end Transparent

end CatLib.TensorCategory
