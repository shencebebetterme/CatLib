/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 10:04:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import CatLib.TensorCategory.TensorAutoequivalence

/-! # Induction of autoequivalences on the Drinfeld center

The action on braided autoequivalence classes of the center and its
injectivity for braided base categories need neither rigidity nor a
finiteness assumption. A braided autoequivalence acts through its
underlying tensor autoequivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace FusionCenter

section Congruence
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] [F.IsEquivalence] [G.IsEquivalence]

instance (e : F ≅ G) [t : e.hom.IsMonoidal] : (mapEquivalenceIso e).hom.IsMonoidal := by
  refine ⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩
  · change (𝟙 _ ≫ ε F) ≫ e.hom.app (𝟙_ C) = 𝟙 _ ≫ ε G
    rw [Category.id_comp,Category.id_comp,t.unit]
  · change (𝟙 _ ≫ μ F X.1 Y.1) ≫ e.hom.app (X.1 ⊗ Y.1) =
      (e.hom.app X.1 ⊗ₘ e.hom.app Y.1) ≫ 𝟙 _ ≫ μ G X.1 Y.1
    rw [Category.id_comp,Category.id_comp,t.tensor]

instance (F : C ⥤ D) (H : D ⥤ E) [F.Monoidal] [H.Monoidal] [F.IsEquivalence]
    [H.IsEquivalence] : (mapEquivalenceComp F H).hom.IsMonoidal := by
  refine ⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩
  · change ((𝟙 _ ≫ ε H) ≫ H.map (𝟙 _ ≫ ε F)) ≫ 𝟙 _ = 𝟙 _ ≫ ε H ≫ H.map (ε F)
    simp
  · change ((𝟙 _ ≫ μ H _ _) ≫ H.map (𝟙 _ ≫ μ F X.1 Y.1)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ H _ _ ≫ H.map (μ F X.1 Y.1)
    simp

end Congruence

section
variable {B C : Type*} [Category* B] [Category* C] [MonoidalCategory B] [MonoidalCategory C]
  (F : B ⥤ C) [F.Monoidal] [F.IsEquivalence]
local notation "E" => mapEquivalence F

/-- The underlying square for transport along an equivalence is the identity on components. -/
def inductionForgetIso : (E) ⋙ Center.forget C ≅ Center.forget B ⋙ F :=
  NatIso.ofComponents (fun X => Iso.refl (F.obj X.1)) (fun f =>
    (Category.comp_id (F.map f.f)).trans (Category.id_comp _).symm)

theorem induction_forget : MonoidallyIsomorphic ((E) ⋙ Center.forget C) (Center.forget B ⋙ F) := by
  refine ⟨inductionForgetIso F,⟨?_,fun X Y => ?_⟩⟩
  · change (𝟙 _ ≫ 𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _)
    simp
  · change (𝟙 _ ≫ 𝟙 _ ≫ μ F X.1 Y.1) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F _ _ ≫ F.map (𝟙 _)
    simp

end

end FusionCenter

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace FusionCenter
open BraidedAutEquivClass
variable (P Q : C ⥤ C) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
    [Q.Monoidal] [Q.IsEquivalence] [Q.Additive] [Q.Linear k]
local notation "U" => Center.forget C

def induce : BraidedAutEquivClass k (Center C) := of (linearMapEquivalence (k := k) P)

theorem induce_congr (h : MonoidallyIsomorphic P Q) : induce k P = induce k Q := by
  obtain ⟨e,t⟩ := h
  exact of_eq_iff.mpr ⟨mapEquivalenceIso e,inferInstance⟩

theorem induce_comp : induce k (P ⋙ Q) = induce k Q * induce k P :=
  Eq.symm <| of_eq_iff.mpr ⟨mapEquivalenceComp P Q,inferInstance⟩

/-- Nikshych–Riepel, Remark 6.6. The tensor section of the forgetful
functor for a braided category makes induction injective. -/
theorem induce_injective [BraidedCategory C] :
    induce k P = induce k Q ↔ MonoidallyIsomorphic P Q := by
  refine ⟨fun e => ?_, induce_congr k P Q⟩
  have a : MonoidallyIsomorphic (mapEquivalence P) (mapEquivalence Q) := of_eq_iff.mp e
  have h := (induction_forget P).symm.trans ((a.whiskerRight (U)).trans (induction_forget Q))
  let J := Center.ofBraided C
  have t := h.whiskerLeft J
  let i (R : C ⥤ C) [R.Monoidal] : J ⋙ (U) ⋙ R ≅ R :=
    NatIso.ofComponents (fun X => Iso.refl (R.obj X)) (fun f =>
      (Category.comp_id (R.map f)).trans (Category.id_comp _).symm)
  have c (R : C ⥤ C) [R.Monoidal] : MonoidallyIsomorphic (J ⋙ (U) ⋙ R) R := by
    refine ⟨i R,⟨?_,fun X Y => ?_⟩⟩
    · change ((Functor.LaxMonoidal.ε R ≫ R.map (𝟙 _)) ≫ R.map (𝟙 _)) ≫ 𝟙 _ = _
      simp
    · change ((Functor.LaxMonoidal.μ R X Y ≫ R.map (𝟙 _)) ≫ R.map (𝟙 _)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ R X Y
      simp
  exact (c P).symm.trans (t.trans (c Q))

end FusionCenter

open FusionCenter

variable (C) in
/-- A tensor autoequivalence acts by a braided autoequivalence of the center. -/
def inductionHom : TensorAutEquivClass k C →* BraidedAutEquivClass k (Center C) :=
  MonoidHom.mk' (Quotient.lift (fun F : LinearTensorAutoequivalence k C => induce k F.functor)
    (fun F H (h : MonoidallyIsomorphic F.functor H.functor) => induce_congr k _ _ h)) (by
      intro a b
      exact Quotient.inductionOn₂ a b fun F H => induce_comp k H.functor F.functor)

@[simp] theorem inductionHom_of (F : LinearTensorAutoequivalence k C) :
    inductionHom k C (TensorAutEquivClass.of F) = induce k F.functor := rfl

/-- Membership in the induction subgroup can be tested on functors. -/
theorem mem_inductionHom_range_iff (a : BraidedAutEquivClass k (Center C)) :
    a ∈ (inductionHom k C).range ↔
      ∃ (P : C ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
        a = induce k P := by
  constructor
  · rintro ⟨b, rfl⟩
    exact Quotient.inductionOn b fun F =>
      ⟨F.functor, F.monoidal, F.equivalence, F.additive, F.linear, rfl⟩
  · rintro ⟨P, m, e, d, l, rfl⟩
    exact ⟨TensorAutEquivClass.of ⟨P⟩, rfl⟩

theorem of_mem_inductionHom_range (F : LinearBraidedEquivalence k (Center C) (Center C)) :
    BraidedAutEquivClass.of F ∈ (inductionHom k C).range ↔
      ∃ (P : C ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
        F.Isomorphic (linearMapEquivalence P) := by
  simp only [mem_inductionHom_range_iff, induce, BraidedAutEquivClass.of_eq_iff]

theorem FusionCenter.induce_id : induce k (𝟭 C) = 1 := map_one (inductionHom k C)

variable [BraidedCategory C]

theorem inductionHom_injective : Function.Injective (inductionHom k C) := by
  intro a b
  exact Quotient.inductionOn₂ a b fun F G e =>
    TensorAutEquivClass.of_eq_iff.mpr ((induce_injective k F.functor G.functor).mp e)

namespace BraidedAutEquivClass

variable (C) in
/-- Forget the braiding on a class of braided autoequivalences. -/
def toTensor : BraidedAutEquivClass k C →* TensorAutEquivClass k C :=
  MonoidHom.mk' (Quotient.lift (fun F : LinearBraidedEquivalence k C C =>
    TensorAutEquivClass.of ⟨F.equiv.functor⟩)
    (fun _ _ h => TensorAutEquivClass.of_eq_iff.mpr h)) (by
      intro a b
      exact Quotient.inductionOn₂ a b fun _ _ => rfl)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem toTensor_injective : Function.Injective (toTensor k C) := by
  intro a b
  exact Quotient.inductionOn₂ a b fun F G h => of_eq_iff.mpr
    (TensorAutEquivClass.of_eq_iff (F := ⟨F.equiv.functor⟩) (G := ⟨G.equiv.functor⟩) |>.mp h)

end BraidedAutEquivClass
end CatLib
