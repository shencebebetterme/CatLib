/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:48:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Components

/-! # Monoidal transformations out of the braid category

Every arrow between the two values on one strand extends, with no
invertibility requirement on that arrow. Relations between braids impose
no extra conditions by naturality of the target braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The tensor and unit equations determine every component. -/
theorem transformation_ext {F G : Braid ⥤ C} [F.Monoidal] [G.Monoidal]
    (s t : F ⟶ G) [NatTrans.IsMonoidal s] [NatTrans.IsMonoidal t]
    (e : s.app strand = t.app strand) : s = t := by
  apply NatTrans.ext
  funext A
  obtain ⟨n⟩ := A
  induction n with
  | zero =>
    apply (cancel_epi (ε F)).mp
    exact (NatTrans.IsMonoidal.unit (τ := s)).trans (NatTrans.IsMonoidal.unit (τ := t)).symm
  | succ n ih =>
    change s.app ((⟨n⟩ : Braid) ⊗ strand) = t.app ((⟨n⟩ : Braid) ⊗ strand)
    apply (cancel_epi (μ F _ _)).mp
    rw [NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.tensor, ih, e]

variable [BraidedCategory C] {F G : Braid ⥤ C} [F.Braided] [G.Braided]

/-- For functors preserving the braiding, the tensor condition already
implies naturality at every braid. -/
theorem natural_of_compatible (t : ∀ A, F.obj A ⟶ G.obj A) (h : ∀ A B, Compatible t A B)
    {A B : Braid} (a : A ⟶ B) : F.map a ≫ t B = t A ≫ G.map a := by
  unfold Compatible at h
  refine hom_induction (fun {X Y} f => F.map f ≫ t Y = t X ≫ G.map f) ?_ ?_ ?_ ?_ ?_ a
  · intro X
    simp
  · apply (cancel_epi (μ F strand strand)).mp
    rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc, h,
      ← Category.assoc (μ F _ _), h, Category.assoc, Functor.LaxBraided.braided,
      braiding_naturality_assoc]
  · intro W X Y Z f g hf hg
    apply (cancel_epi (μ F W Y)).mp
    rw [← μ_natural_assoc, h, ← Category.assoc (μ F _ _), h,
      Category.assoc, ← μ_natural, ← Category.assoc, tensorHom_comp_tensorHom, hf, hg,
      ← tensorHom_comp_tensorHom, Category.assoc]
  · intro X Y Z f g hf hg
    rw [F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
  · intro X Y f hf
    apply (cancel_mono (G.map f)).mp
    rw [Category.assoc, Category.assoc, ← hf, ← G.map_comp, IsIso.inv_hom_id, G.map_id,
      Category.comp_id, ← Category.assoc, ← F.map_comp, IsIso.inv_hom_id, F.map_id, Category.id_comp]

/-- The natural transformation extending the given map on the generator. -/
def extend (f : F.obj strand ⟶ G.obj strand) : F ⟶ G where
  app := components f
  naturality _ _ a := natural_of_compatible _ (components_tensor f) a

instance extendMonoidal (f : F.obj strand ⟶ G.obj strand) : NatTrans.IsMonoidal (extend f) where
  unit := components_unit f
  tensor := components_tensor f

theorem existsUnique_transformation (f : F.obj strand ⟶ G.obj strand) :
    ∃! t : F ⟶ G, NatTrans.IsMonoidal t ∧ t.app strand = f := by
  refine ⟨extend f, ⟨inferInstance, components_strand f⟩, ?_⟩
  rintro t ⟨ht, e⟩
  exact transformation_ext _ _ (e.trans (components_strand f).symm)

end CatLib.Braid
