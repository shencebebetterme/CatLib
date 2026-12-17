/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:13:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear
public import CatLib.FusionCategory.Center.RelativeSupported
public import CatLib.FusionCategory.MugerLattice
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Intertwiners between the two relative central sections

A monomorphism from a positive lift into a negative lift forces its source
to centralize the testing subcategory. Tensor adjunction turns intertwiners
between pairs of lifts into intertwiners of this form.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
namespace CatLib.RelativeCenter
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Category* D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- A monic intertwiner between opposite sections forces centralization. -/
theorem centralizes_of_sectionMono [RightRigidCategory C] {A B : C}
    (f : (positive F).obj A ⟶ (negative F).obj B) [Mono f.f] (U : D) :
    Centralizes A (F.obj U) := by
  let V := F.obj U
  let := (tensorLeftAdjunction V Vᘁ).isRightAdjoint
  have : Mono (V ◁ f.f) := (tensorLeft V).map_mono f.f
  apply (centralizes_iff_braiding ..).mpr
  apply (cancel_mono (V ◁ f.f)).mp
  exact (f.comm U).symm.trans (braiding_inv_naturality_left f.f V)

/-- The relative positive section carries duality data with the underlying
evaluation and coevaluation. -/
@[instance_reducible] def positivePairing (A B : C) [ExactPairing A B] :
    ExactPairing ((positive F).obj A) ((positive F).obj B) := by
  let P := positive F
  let : ExactPairing ((forget F).obj ((positive F).obj A)) ((forget F).obj ((positive F).obj B)) :=
    inferInstanceAs (ExactPairing A B)
  apply ExactPairing.ofFaithful (forget F)
    (Functor.LaxMonoidal.μ P B A ≫ P.map (ε_ A B) ≫ Functor.OplaxMonoidal.η P)
    (Functor.LaxMonoidal.ε P ≫ P.map (η_ A B) ≫ Functor.OplaxMonoidal.δ P A B)
  · change (𝟙 _ ≫ 𝟙 _) ≫ ε_ A B ≫ (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ ε_ A B ≫ 𝟙 _
    simp
  · change (𝟙 _ ≫ 𝟙 _) ≫ η_ A B ≫ (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ η_ A B ≫ 𝟙 _
    simp

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C]

/-- Move a left positive factor and a right negative factor across a relative Hom space. -/
def pairHomEquiv (a b x y : C) :
    ((positive F).obj a ⊗ (negative F).obj b ⟶ (positive F).obj x ⊗ (negative F).obj y) ≃ₗ[k]
      ((positive F).obj ((xᘁ : C) ⊗ a) ⟶ (negative F).obj (y ⊗ (bᘁ : C))) := by
  let P := positive F
  let N := negative F
  let := positivePairing F x (xᘁ : C)
  let : ExactPairing (N.obj b) (N.obj (bᘁ : C)) := by
    let := reverseBraiding C
    exact positivePairing F _ _
  let : N.Monoidal := by
    let := reverseBraiding C
    exact inferInstanceAs ((Center.ofBraided C ⋙ restrict F).Monoidal)
  exact (tensorRightHomLinearEquiv k (P.obj a) (N.obj b) (N.obj (bᘁ : C)) (P.obj x ⊗ N.obj y)).trans
    ((Linear.homCongr k (Iso.refl _) (α_ (P.obj x) (N.obj y) (N.obj (bᘁ : C)))).trans
    ((tensorLeftHomLinearEquiv k (P.obj a) (P.obj x) (P.obj (xᘁ : C)) (N.obj y ⊗ N.obj (bᘁ : C))).symm.trans
    (Linear.homCongr k (Functor.Monoidal.μIso P _ _) (Functor.Monoidal.μIso N _ _))))

end CatLib.RelativeCenter

namespace CatLib.ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- A nonzero intertwiner from a positive to a negative lift has a centralizing
simple constituent in its source. -/
theorem exists_centralizing_constituent {A B : C}
    (f : (RelativeCenter.positive S.property.ι).obj A ⟶ (RelativeCenter.negative S.property.ι).obj B)
    (hf : f.f ≠ 0) : ∃ i : SimpleClass C, S.centralizer.mem i ∧ ∃ g : i.rep ⟶ A, g ≫ f.f ≠ 0 := by
  obtain ⟨i, g, hg⟩ : ∃ (i : SimpleClass C) (g : i.rep ⟶ A), g ≫ f.f ≠ 0 := by
    by_contra! h
    exact hf (FusionCenter.hom_ext_from_simple k (X := A) (Y := B)
      (fun i g => (h i g).trans comp_zero.symm))
  let a := (RelativeCenter.positive S.property.ι).map g ≫ f
  let : Mono a.f := mono_of_nonzero_from_simple (X := i.rep) (Y := B) hg
  refine ⟨i, (S.centralizer.simple_rep i).mp ?_, g, hg⟩
  rw [centralizer, centralizerClasses_property]
  exact fun U h => RelativeCenter.centralizes_of_sectionMono S.property.ι a ⟨U,h⟩

end CatLib.ClosedSimpleClasses
