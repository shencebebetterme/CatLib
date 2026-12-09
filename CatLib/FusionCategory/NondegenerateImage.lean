module

public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.MugerDoubleCentralizer

/-! # Nondegeneracy of complementary fusion subcategories

In a nondegenerate braided fusion category, the centralizer of a
nondegenerate full fusion subcategory is nondegenerate. The statement below
allows both subcategories to be presented by fully faithful tensor functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

namespace FusionImage
variable (k : Type*) [Field k] [IsAlgClosed k] {C D E : Type*}
  [Category* C] [Category* D] [Category* E] [FusionCategory k C] [FusionCategory k D]
  [BraidedFusionCategory k E]
  (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful)
  (G : D ⥤ E) [G.Additive] [G.Linear k] [G.Monoidal] (gg : G.FullyFaithful)

/-- An essential image is the centralizer of a second one if this can be
tested against the objects `FX` themselves. -/
theorem centralizer_eq (test : ∀ W, G.essImage W ↔ ∀ X, Centralizes (F.obj X) W) :
    (classes k F ff).centralizer = classes k G gg := by
  apply SetLike.ext
  intro i
  change (classes k F ff).centralizer.mem i ↔ (classes k G gg).mem i
  rw [← ClosedSimpleClasses.simple_rep, ← ClosedSimpleClasses.simple_rep,
    ClosedSimpleClasses.centralizer, centralizerClasses_property, property k G gg, test]
  constructor
  · exact fun h X => (h _ ((property k F ff _).mpr (F.obj_mem_essImage X))).symm
  · intro h Z hz
    obtain ⟨X, ⟨e⟩⟩ := (property k F ff Z).mp hz
    exact (h X).symm.of_mono_right e.inv

end FusionImage

section Braiding
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- A faithful braided tensor functor detects `c_{Y,X} c_{X,Y} = id`. -/
theorem centralizes_map_iff (F : C ⥤ D) [F.Braided] [F.Faithful] (X Y : C) :
    Centralizes (F.obj X) (F.obj Y) ↔ Centralizes X Y := by
  change (β_ _ _).hom ≫ (β_ _ _).hom = 𝟙 _ ↔ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _
  rw [← F.map_injective.eq_iff, ← cancel_epi (Functor.LaxMonoidal.μ F X Y), F.map_comp, F.map_id,
    Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided, Category.comp_id,
    ← Category.assoc, ← cancel_mono (Functor.LaxMonoidal.μ F X Y), Category.id_comp]

/-- Reversing both crossings preserves Müger centralization. -/
theorem centralizes_reverse_iff (X Y : C) :
    (letI := reverseBraiding C; Centralizes X Y) ↔ Centralizes X Y := by
  let b := ‹BraidedCategory C›
  let rev := reverseBraiding C
  exact (@centralizes_iff_braiding C _ _ rev X Y).trans (eq_comm.trans (@centralizes_iff_braiding C _ _ b X Y).symm)

end Braiding

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The triviality of the Müger center is invariant under `c ↦ cʳᵉᵛ`. -/
theorem nondegenerate_reverse [BraidedCategory C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    (nd : IsMugerNondegenerate C) :
    letI := reverseBraiding C
    IsMugerNondegenerate C := by
  funext X
  rw [← nd]
  exact propext ⟨fun h Y hy => (centralizes_reverse_iff X Y).mp (h Y hy),
    fun h Y hy => (centralizes_reverse_iff X Y).mpr (h Y hy)⟩

/-- A tensor embedding detects finite sums of units via `F(⊕ 𝟙) ≅ ⊕ 𝟙`. -/
theorem isSumOfTensorUnits_map_iff [Preadditive C] [Preadditive D] [HasFiniteBiproducts C]
    [HasFiniteBiproducts D] (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (ff : F.FullyFaithful) (X : C) : IsSumOfTensorUnits (F.obj X) ↔ IsSumOfTensorUnits X := by
  let u (n : ℕ) : F.obj (⨁ fun _ : Fin n => 𝟙_ C) ≅ ⨁ fun _ : Fin n => 𝟙_ D :=
    F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => (Functor.Monoidal.εIso F).symm)
  exact ⟨fun ⟨n,⟨e⟩⟩ => ⟨n,⟨ff.preimageIso (e ≪≫ (u n).symm)⟩⟩,
    fun ⟨n,⟨e⟩⟩ => ⟨n,⟨F.mapIso e ≪≫ u n⟩⟩⟩

end

attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k E]

namespace FusionImage
variable [CharZero k] [Fintype (SimpleClass E)]
  (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Braided] (ff : F.FullyFaithful)
  (G : D ⥤ E) [G.Additive] [G.Linear k] [G.Braided] (gg : G.FullyFaithful)

include ff gg in
/-- If `im(G) = im(F)′` and the source of `F` and ambient category are
nondegenerate, then the source of `G` is nondegenerate. -/
theorem nondegenerate_complement (ndC : IsMugerNondegenerate C) (ndE : IsMugerNondegenerate E)
    (test : ∀ W, G.essImage W ↔ ∀ X, Centralizes (F.obj X) W) : IsMugerNondegenerate D := by
  let := ff.faithful
  let := gg.faithful
  let S := classes k F ff
  let B := classes k G gg
  have cent : S.centralizer = B := centralizer_eq k F ff G gg test
  have dbl : B.centralizer = S := cent ▸ S.doubleCentralizer_of_ambient_nondegenerate ndE
  funext M
  apply propext
  constructor
  · intro tr
    have hb : B.centralizer.property (G.obj M) := by
      rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
      intro Z hz
      obtain ⟨Y,⟨e⟩⟩ := (property k G gg Z).mp hz
      exact ((centralizes_map_iff G M Y).mpr (tr Y trivial)).of_mono_right e.inv
    rw [dbl] at hb
    obtain ⟨X,⟨e⟩⟩ := (property k F ff _).mp hb
    have tx : braidedCentralizer (⊤ : ObjectProperty C) X := fun Y _ =>
      (centralizes_map_iff F X Y).mp (((test _).mp (G.obj_mem_essImage M) Y).of_mono_right e.hom).symm
    obtain ⟨n,⟨s⟩⟩ := (isSumOfTensorUnits_map_iff F ff X).mpr ((congrFun ndC X).mp tx)
    exact (isSumOfTensorUnits_map_iff G gg M).mp ⟨n,⟨e.symm ≪≫ s⟩⟩
  · rintro ⟨n,⟨e⟩⟩ Y _
    exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ D)
      (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm

end FusionImage
end CatLib
