/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:44 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Coefficients

/-! # Detecting a translation isomorphism by a family of crossings

A family on a single homogeneous component, natural in the test object
and linear for the right action of the neutral component, is uniquely
the crossed braiding followed by a translation isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {g : G} {X Y : C}

namespace CrossedBraiding
variable [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
local notation "T" a:max => act C a

/-- The right action of a neutral test is specified by the ordinary
neutral crossing. No multiplication constraint for the other degrees
is required for this single coefficient. -/
theorem existsUnique_withMap (hf : γ.IsFaithful) (g : G)
    (e : ∀ M, γ.component k C g M → (M ⊗ X ≅ Y ⊗ M))
    (nat : ∀ {M N} (m : γ.component k C g M) (n : γ.component k C g N) (f : M ⟶ N),
      f ▷ X ≫ (e N n).hom = (e M m).hom ≫ Y ◁ f)
    (mod : ∀ M N (m : γ.component k C g M) (n : γ.component k C 1 N)
      (p : γ.component k C g (M ⊗ N)),
      M ◁ (B.neutralIso n X).hom ≫ (α_ M X N).inv ≫ (e M m).hom ▷ N ≫ (α_ Y M N).hom =
        (α_ M N X).inv ≫ (e _ p).hom) :
    ∃! i : (T g).obj X ≅ Y, ∀ M m, B.withMap m i.hom = (e M m).hom := by
  let d (M : C) (m : γ.component k C g M) := (B.cross m X).symm ≪≫ e M m
  have u : ∃! f : (T g).obj X ⟶ Y, ∀ M m, (d M m).hom = f ▷ M := by
    apply γ.existsUnique_component_map_on hf g (fun M m => (d M m).hom)
    · intro M N m n f
      apply (cancel_epi (B.cross m X).hom).mp
      simp only [d,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      rw [← B.naturality_left_assoc m n,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,nat m n]
    · intro M N m n p
      apply (cancel_epi ((α_ M N X).inv ≫ (B.cross p X).hom)).mp
      have w := B.withMap_neutral m n p (𝟙 ((T g).obj X))
      simp only [withMap,id_whiskerRight,Category.comp_id] at w
      rw [Category.assoc,show (B.cross p X).hom ≫ (d _ p).hom = (e _ p).hom from
        Iso.hom_inv_id_assoc _ _, ← w]
      simp only [d,Iso.trans_hom,Iso.symm_hom,comp_whiskerRight,Category.assoc,
        Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]
      exact (mod M N m n p).symm
  obtain ⟨f,q,_⟩ := u
  let := γ.isIso_of_component hf f g (fun M => by rw [← q M.obj M.property]; infer_instance)
  have r (M) (m : γ.component k C g M) : B.withMap m f = (e M m).hom := by
    rw [withMap,← q M m]
    exact Iso.hom_inv_id_assoc _ _
  refine ⟨asIso f,r,?_⟩
  intro i p
  exact Iso.ext (B.withMap_ext hf fun M m => (p M m).trans (r M m).symm)

end CrossedBraiding
end CatLib
