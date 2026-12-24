/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:00:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Comparison
public import CatLib.CategoryTheory.Monoidal.Braid.Universal

/-! # The free braided monoidal category on a set of colours

For every braided monoidal target, restriction to the generating wires
is an equivalence with the category of families in the target. Both
functors and the monoidal transformations on the inverse side are explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FreeBraided
open CategoryTheory MonoidalCategory StringDiagram Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {c d : I → C}

/-- A family of morphisms acts on the individual factors. -/
def interpretMap (t : c ⟶ d) : interpret c ⟶ interpret d where
  app A := A.word.map t
  naturality A B f := by
    obtain ⟨p, rfl⟩ := generated f
    rw [interpret_path, interpret_path]
    exact (p.iso_naturality t).symm

instance interpretMapMonoidal (t : c ⟶ d) : NatTrans.IsMonoidal (interpretMap t) where
  unit := Category.id_comp _
  tensor _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

omit [BraidedCategory C] in
theorem transformation_ext {F G : FreeBraided I ⥤ C} [F.Monoidal] [G.Monoidal]
    (s t : F ⟶ G) [NatTrans.IsMonoidal s] [NatTrans.IsMonoidal t]
    (h : ∀ i, s.app (generator i) = t.app (generator i)) : s = t := by
  apply NatTrans.ext
  funext A
  obtain ⟨a⟩ := A
  induction a with
  | wire i => exact h i
  | empty =>
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
    exact (NatTrans.IsMonoidal.unit (τ := s)).trans (NatTrans.IsMonoidal.unit (τ := t)).symm
  | pair a b ha hb =>
    change s.app ((⟨a⟩ : FreeBraided I) ⊗ ⟨b⟩) = t.app ((⟨a⟩ : FreeBraided I) ⊗ ⟨b⟩)
    apply (cancel_epi (Functor.LaxMonoidal.μ F _ _)).mp
    rw [NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.tensor, ha, hb]

variable (I C)

/-- Restriction to generators. -/
def restrict : BraidedFunctor (FreeBraided I) C ⥤ (I → C) where
  obj F := F.toFunctor.obj ∘ generator
  map t i := (BraidedFunctor.hom t).app (generator i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Fullness uses the canonical comparison on both sides of a map. -/
def fullyFaithful : (restrict I C).FullyFaithful where
  preimage {F G} t := BraidedFunctor.homMk
    ((comparison F.toFunctor).inv ≫ interpretMap t ≫ (comparison G.toFunctor).hom)
  map_preimage {F G} t := by
    funext i
    change 𝟙 _ ≫ t i ≫ 𝟙 _ = t i
    rw [Category.id_comp, Category.comp_id]
  preimage_map {F G} t := by
    apply BraidedFunctor.hom_ext
    apply transformation_ext
    intro i
    change 𝟙 _ ≫ (BraidedFunctor.hom t).app (generator i) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]

/-- Extend every family by evaluating the labelled paths. -/
def lift : (I → C) ⥤ BraidedFunctor (FreeBraided I) C where
  obj c := ⟨interpret c, inferInstance⟩
  map t := BraidedFunctor.homMk (interpretMap t)
  map_id c := BraidedFunctor.hom_ext (NatTrans.ext (funext fun A => A.word.map_id c))
  map_comp f g :=
    BraidedFunctor.hom_ext (NatTrans.ext (funext fun A => A.word.map_comp f g))

def unit : 𝟭 (BraidedFunctor (FreeBraided I) C) ≅ restrict I C ⋙ lift I C :=
  NatIso.ofComponents (fun F =>
    (fullyFaithful I C).preimageIso (X := F) (Y := (lift I C).obj ((restrict I C).obj F))
      (Iso.refl _)) (by
    intro F G t
    apply (fullyFaithful I C).map_injective
    simp only [Functor.id_map, Functor.comp_map, (restrict I C).map_comp,
      Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage, Iso.refl_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Universal property on an arbitrary, possibly infinite, set of generators. -/
def universal : BraidedFunctor (FreeBraided I) C ≌ (I → C) :=
  CategoryTheory.Equivalence.mk (restrict I C) (lift I C) (unit I C)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro c d f
      rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl))

theorem universal_obj (F : BraidedFunctor (FreeBraided I) C) (i : I) :
    (universal I C).functor.obj F i = F.toFunctor.obj (generator i) := rfl

theorem universal_inverse (c : I → C) :
    ((universal I C).inverse.obj c).toFunctor = interpret c := rfl

end CatLib.FreeBraided
