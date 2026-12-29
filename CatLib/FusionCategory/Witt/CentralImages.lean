/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:55:38 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CentralEquivalence
public import CatLib.FusionCategory.ImageDecomposition

/-! # Central functors with equal underlying image

Two commuting central lifts that forget to full tensor embeddings with
the same image identify the sources with opposite braidings. The common
image may be a proper fusion subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem inclusion_monoidal {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B] (F : C ⥤ B) [F.Monoidal]
    (ff : F.FullyFaithful) (P : ObjectProperty B) [P.IsMonoidal]
    (h : ∀ W, P W ↔ F.essImage W) :
    let L := equivalenceToFullImage F ff P h
    let : L.functor.Monoidal := monoidalLift P F _
    let i : L.functor ⋙ P.ι ≅ F := Iso.refl _
    i.hom.IsMonoidal := by
  intro L m i
  refine ⟨?_,?_⟩
  · change (𝟙 _ ≫ ε F) ≫ 𝟙 _ = _
    simp
  intro Y Z
  change (𝟙 _ ≫ μ F Y Z) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F Y Z
  simp

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k B]
    [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ Center B) [F.Braided] [F.Additive] [F.Linear k]
    (G : D ⥤ Center B) [G.Braided] [G.Additive] [G.Linear k]

local notation "f" => (F ⋙ Center.forget B)
local notation "g" => (G ⋙ Center.forget B)

/-- The comparison is anti-braided because the half-braidings centralize
one another, even when the common image is proper. -/
theorem equivalent_of_common_image (ff : (f).FullyFaithful) (gg : (g).FullyFaithful)
    (comm : ∀ V W, Centralizes (F.obj V) (G.obj W))
    (same : ∀ W, (f).essImage W ↔ (g).essImage W) :
    let := reverseBraiding D
    Nonempty (LinearBraidedEquivalence k C D) := by
  let S := FusionImage.classes k (f) ff
  let a := FusionImage.property k (f) ff
  let b := fun W => (a W).trans (same W)
  let L := equivalenceToFullImage (f) ff S.property a
  let R := equivalenceToFullImage (g) gg S.property b
  let : L.functor.Monoidal := monoidalLift S.property (f) _
  let : L.functor.Additive := ⟨by intros; exact S.property.hom_ext (f).map_add⟩
  let : L.functor.Linear k := ⟨by intros; exact S.property.hom_ext ((f).map_smul _ _)⟩
  let : R.functor.Monoidal := monoidalLift S.property (g) _
  let : R.functor.Additive := ⟨by intros; exact S.property.hom_ext (g).map_add⟩
  let : R.functor.Linear k := ⟨by intros; exact S.property.hom_ext ((g).map_smul _ _)⟩
  let := R.inverseMonoidal
  let : R.counitIso.hom.IsMonoidal := inferInstanceAs R.counit.IsMonoidal
  let H := L.functor ⋙ R.inverse
  let i : L.functor ⋙ S.property.ι ≅ (f) := Iso.refl _
  let j : R.functor ⋙ S.property.ι ≅ (g) := Iso.refl _
  let : i.hom.IsMonoidal := inclusion_monoidal (f) ff S.property a
  let : j.hom.IsMonoidal := inclusion_monoidal (g) gg S.property b
  let t : H ⋙ R.functor ≅ L.functor :=
    Functor.associator L.functor R.inverse R.functor ≪≫
      Functor.isoWhiskerLeft L.functor R.counitIso ≪≫ L.functor.rightUnitor
  let : t.hom.IsMonoidal := by
    unfold t
    simp only [Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  let e : H ⋙ (g) ≅ (f) :=
    Functor.isoWhiskerLeft H j.symm ≪≫ (Functor.associator H R.functor S.property.ι).symm ≪≫
      Functor.isoWhiskerRight t S.property.ι ≪≫ i
  let : e.hom.IsMonoidal := by
    unfold e
    simp only [Iso.trans_hom,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,Iso.symm_hom]
    infer_instance
  let := gg.faithful
  have w := comparison_reverses_braiding F G comm H e
  let m : H.Monoidal := inferInstance
  let := reverseBraiding D
  exact ⟨{ equiv := L.trans R.symm
           braided := { m with braided := w }
           additive := inferInstanceAs H.Additive
           linear := inferInstanceAs (H.Linear k) }⟩

omit [BraidedCategory C] [BraidedCategory D] in
private theorem image_le_of_two
    (H : C ⥤ B) [H.Monoidal] [H.Additive] [H.Linear k]
    (K : D ⥤ B) [K.Monoidal] [K.Additive] [K.Linear k]
    (hh : H.FullyFaithful) (kk : K.FullyFaithful)
    (rank : Nat.card (SimpleClass C) = 2)
    (V : C) [Simple V] (ne : ¬ Nonempty (V ≅ 𝟙_ C)) (W : D) (e : H.obj V ≅ K.obj W) :
    FusionImage.classes k H hh ≤ FusionImage.classes k K kk := by
  let := hh.full
  let := hh.faithful
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  intro i hi
  obtain ⟨A,⟨a⟩⟩ := (show H.essImage i.rep from hi)
  let : Simple (H.obj A) := Simple.of_iso a
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) H).1
  let := H.simple_of_simple_obj A
  change K.essImage i.rep
  by_cases u : Nonempty (A ≅ 𝟙_ C)
  · obtain ⟨v⟩ := u
    exact ⟨𝟙_ D,⟨(Functor.Monoidal.εIso K).symm ≪≫ Functor.Monoidal.εIso H ≪≫
      H.mapIso v.symm ≪≫ a⟩⟩
  have h : SimpleClass.of V = SimpleClass.of A :=
    ((Nat.card_eq_two_iff' (SimpleClass.of (𝟙_ C))).mp rank).unique
      (mt SimpleClass.of_eq_iff.mp ne) (mt SimpleClass.of_eq_iff.mp u)
  obtain ⟨v⟩ := SimpleClass.of_eq_iff.mp h
  exact ⟨W,⟨e.symm ≪≫ H.mapIso v ≪≫ a⟩⟩

/-- In rank two, a single shared nonunit generator suffices. -/
theorem equivalent_of_common_simple (ff : (f).FullyFaithful) (gg : (g).FullyFaithful)
    (comm : ∀ V W, Centralizes (F.obj V) (G.obj W))
    (r : Nat.card (SimpleClass C) = 2) (s : Nat.card (SimpleClass D) = 2)
    (V : C) [Simple V] (W : D) [Simple W] (ne : ¬ Nonempty (V ≅ 𝟙_ C))
    (e : (F.obj V).1 ≅ (G.obj W).1) :
    letI := reverseBraiding D
    Nonempty (LinearBraidedEquivalence k C D) := by
  have nw : ¬ Nonempty (W ≅ 𝟙_ D) := by
    rintro ⟨w⟩
    exact ne ⟨ff.preimageIso (e ≪≫ (g).mapIso w ≪≫ (Functor.Monoidal.εIso (g)).symm ≪≫
      Functor.Monoidal.εIso (f))⟩
  have eq := le_antisymm (image_le_of_two k (f) (g) ff gg r V ne W e)
    (image_le_of_two k (g) (f) gg ff s W nw V e.symm)
  apply equivalent_of_common_image k F G ff gg comm
  intro U
  rw [← FusionImage.property k (f) ff,← FusionImage.property k (g) gg,eq]

end CatLib.FusionCenter
