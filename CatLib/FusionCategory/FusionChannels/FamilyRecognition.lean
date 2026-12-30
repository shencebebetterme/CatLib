/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:17:42 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.GeneratorFamily
public import CatLib.FusionCategory.FusionChannels.GeneratorRecognition

/-! # Monoidal recognition from a generating family of tensor links

It suffices to lift morphisms from one generator to another and from
one generator to a product of two. Neither a single additive generator
nor closure of the family under tensor products is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {I : Type*} {V : I → C} {W : I → D}

/-- Extend the comparison on a family containing all simples as summands. -/
theorem monoidal_of_spanned (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (L : ∀ i, TensorLink F (V i) (W i))
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))
    (gen : ∀ i, Spanned L (L i)) (mult : ∀ i j, Spanned L ((L i).mul (L j))) :
    Nonempty F.Monoidal := by
  obtain ⟨u,t⟩ := extend_family e L cover (fun i j => gen j i)
  have tensor (A : C) (i j : I) :
      (u.hom.app A).app (V i ⊗ V j) = (((L i).mul (L j)).μ e A).hom := by
    apply test_family V cover (F ⋙ tensorLeft (F.obj A))
    intro m f
    refine (ChannelComparison.Labels.natR F u A f).trans ?_
    change (u.hom.app A).app (V m) ≫ _ = _
    rw [t]
    exact ((mult i j m f).natural e A).symm
  have a := association_of_family u V cover (by
    intro A n m
    change (u.hom.app A).app _ ▷ _ ≫ (u.hom.app _).app _ ≫ _ =
      _ ≫ F.obj A ◁ (u.hom.app _).app _ ≫ (u.hom.app _).app _
    rw [t,t,t]
    erw [tensor]
    exact ((L n).μ_mul e (L m) A).symm)
  exact ⟨(coreMonoidalOfAssociativity F e (fun A B => (u.app A).app B)
    (ChannelComparison.Labels.natural F u) a).toMonoidal⟩

/-- A Schur family needs only the product test. -/
theorem monoidal_of_generators (e : 𝟙_ D ≅ F.obj (𝟙_ C)) (d : SchurGenerators k I C)
    (same : d.obj = V) (L : ∀ i, TensorLink F (V i) (W i))
    (mult : ∀ i j, Spanned L ((L i).mul (L j))) : Nonempty F.Monoidal := by
  refine monoidal_of_spanned e L ?_ (Spanned.generator d same L) mult
  intro i
  obtain ⟨j,⟨w⟩⟩ := d.exists_iso_simple i.rep
  subst V
  exact ⟨j,⟨⟨w.inv,w.hom,w.inv_hom_id⟩⟩⟩

end CatLib.TensorLink
