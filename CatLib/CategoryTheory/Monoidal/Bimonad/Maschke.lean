/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:49:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.FreeCoaction

/-! # Maschke's theorem for Hopf monads

Only the projection formula at the unit is needed.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

def NormalizedCointegral (T : Monad C) [IsBimonad T] :=
  ∃ i : 𝟙_ C ⟶ T.obj (𝟙_ C),
    T.map i ≫ T.μ.app (𝟙_ C) = η T.toFunctor ≫ i ∧ i ≫ η T.toFunctor = 𝟙 _

theorem cointegral_iff : NormalizedCointegral T ↔ IsSplitEpi (η T.free) := by
  constructor
  · rintro ⟨i,h,e⟩
    refine ⟨⟨⟨i,h⟩,?_⟩⟩
    apply T.forget.map_injective
    exact e
  · rintro ⟨⟨i,e⟩⟩
    exact ⟨i.f,i.h,congrArg T.forget.map e⟩

noncomputable def cointegralSection (h : RightPreHopf T) (i : 𝟙_ T.Algebra ⟶ T.free.obj (𝟙_ C))
    (e : i ≫ η T.free = 𝟙 _) : NaturalSection T := by
  letI : ∀ M : T.Algebra, IsIso (projection M) := h
  refine ⟨fun M => (ρ_ M).inv ≫ M ◁ i ≫ inv (projection M),?_,?_⟩
  · intro M N f
    apply (cancel_mono (projection N)).mp
    simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,projection_natural,
      IsIso.inv_hom_id_assoc,rightUnitor_inv_naturality_assoc,whisker_exchange]
  · intro M
    rw [← projection_counit,Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc,e,whiskerLeft_id,Category.id_comp,Iso.inv_hom_id]

theorem cointegral_of_semisimple (p : Semisimple T) : NormalizedCointegral T :=
  cointegral_iff.mpr (p (𝟙_ T.Algebra))

theorem separable_of_cointegral (h : RightPreHopf T) (p : NormalizedCointegral T) :
    Nonempty (MonadSeparation T) := by
  obtain ⟨⟨i,e⟩⟩ := cointegral_iff.mp p
  exact ⟨(cointegralSection h i e).separation⟩

omit [MonoidalCategory C] [IsBimonad T] in
theorem semisimple_of_separable (s : MonadSeparation T) : Semisimple T :=
  semisimple_iff_retract.mpr fun M => ⟨M.A,⟨s.freeRetract M⟩⟩

/-- Theorem 6.5, including its three implications. -/
theorem maschke [LeftRigidCategory C] (s : RightAntipode T) :
    (Semisimple T ↔ Nonempty (MonadSeparation T)) ∧
    (Nonempty (MonadSeparation T) ↔ NormalizedCointegral T) := by
  have a := @cointegral_of_semisimple C _ _ T _
  have b := separable_of_cointegral s.rightHopf
  have c : Nonempty (MonadSeparation T) → Semisimple T := fun ⟨t⟩ => semisimple_of_separable t
  exact ⟨⟨b ∘ a,c⟩,⟨a ∘ c,b⟩⟩

end CatLib.Bimonad
