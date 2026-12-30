/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:50:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LineConjugation
public import CatLib.TensorCategory.Center.Dual
public import CatLib.TensorCategory.Center.Intertwining

/-! # Half-braidings and inner tensor functors

An autoequivalence is conjugation by an invertible object precisely
when it crosses that object to the identity. In particular, conjugation
is trivial precisely on objects admitting half-braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category CentralEnd.Inner
open Functor.Monoidal Functor.LaxMonoidal FactorTransport FactorTrees
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [MonoidalCategory C] {m : C}

namespace Radford.Crossing

/-- Reversing a half-braiding gives a crossing between identity functors. -/
def ofHalfBraiding (b : HalfBraiding m) : Intertwiner (𝟭 C) (𝟭 C) m where
  iso X := (b.β X).symm
  natural {X Y} f := by
    change f ▷ m ≫ (b.β Y).inv = (b.β X).inv ≫ m ◁ f
    rw [Iso.comp_inv_eq,assoc,Iso.eq_inv_comp,b.naturality]
  tensor X Y := by
    change 𝟙 _ ▷ m ≫ (b.β _).inv = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ m ◁ 𝟙 _
    rw [id_whiskerRight,id_comp,whiskerLeft_id,comp_id,b.monoidal_inv]
    rfl

def toHalfBraiding (s : Intertwiner (𝟭 C) (𝟭 C) m) : HalfBraiding m where
  β X := (s.iso X).symm
  naturality {X Y} f := by
    change m ◁ f ≫ (s.iso Y).inv = (s.iso X).inv ≫ f ▷ m
    rw [Iso.comp_inv_eq,assoc,Iso.eq_inv_comp]
    exact (s.natural f).symm
  monoidal X Y := by
    have p := s.tensor X Y
    change 𝟙 _ ▷ m ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ m ◁ 𝟙 _ at p
    rw [id_whiskerRight,id_comp,whiskerLeft_id,comp_id] at p
    change (s.iso (X ⊗ Y)).inv = _
    apply Iso.inv_ext
    rw [p]
    simp

def halfBraidingEquiv (m : C) : HalfBraiding m ≃ Intertwiner (𝟭 C) (𝟭 C) m :=
  ⟨ofHalfBraiding,toHalfBraiding,fun _ => rfl,fun _ => rfl⟩

/-- Every object intertwines the forgetful functor from the center with itself. -/
def forget (m : C) : Intertwiner (Center.forget C) (Center.forget C) m where
  iso Z := Z.2.β m
  natural f := f.comm _
  tensor X Y := by
    change 𝟙 _ ▷ m ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ m ◁ 𝟙 _
    rw [id_whiskerRight,id_comp,whiskerLeft_id,comp_id]
    change (((Center.tensorObj X Y).2).β m).hom = _
    simp only [Center.tensorObj,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rfl

end Radford.Crossing

namespace IsTensorInvertible
variable (h : IsTensorInvertible m)

def conjugationCrossing : Intertwiner h.conjugation (𝟭 C) m where
  iso := h.conjugationIso
  natural := h.conjugation_natural
  tensor X Y := by
    have p := h.conjugation_tensor X Y
    unfold Intertwines at p
    change μ h.conjugation X Y ▷ m ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ m ◁ 𝟙 _
    rw [p]
    simp only [stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
      whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,Functor.id_obj]

theorem isomorphic_conjugation_iff (F : C ⥤ C) [F.Monoidal] :
    MonoidallyIsomorphic F h.conjugation ↔ Nonempty (Intertwiner F (𝟭 C) m) := by
  let := h.isEquivalence_tensorRight
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨h.conjugationCrossing.changeSource ⟨i, NatTrans.IsMonoidal.tensor (τ := i.hom)⟩⟩
  · rintro ⟨t⟩
    exact t.monoidallyIsomorphic h.conjugationCrossing

theorem trivial_conjugation_iff :
    MonoidallyIsomorphic (𝟭 C) h.conjugation ↔ Nonempty (HalfBraiding m) :=
  (h.isomorphic_conjugation_iff _).trans (Radford.Crossing.halfBraidingEquiv m).symm.nonempty_congr

theorem conjugation_forget :
    MonoidallyIsomorphic (Center.forget C) (Center.forget C ⋙ h.conjugation) := by
  let := h.isEquivalence_tensorRight
  exact (Radford.Crossing.forget m).monoidallyIsomorphic
    (h.conjugationCrossing.whisker (Center.forget C))

end IsTensorInvertible
end CatLib
