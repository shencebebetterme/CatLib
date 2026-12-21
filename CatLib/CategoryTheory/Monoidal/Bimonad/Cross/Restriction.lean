/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:13:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadMap
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Inverse

/-! # The monoidal structure of restriction and the quotient bimonad -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] {T P : Monad C} [IsBimonad T] [IsBimonad P]
    {f : T ⟶ P} (t : IsBimonadHom f)
local notation "R" => Monad.algebraFunctorOfMonadHom f

def restrictUnit (t : IsBimonadHom f) : 𝟙_ T.Algebra ≅ (R).obj (𝟙_ P.Algebra) :=
  Monad.Algebra.isoMk (Iso.refl (𝟙_ C)) (by
    change T.map (𝟙 _) ≫ f.app _ ≫ η P.toFunctor = η T.toFunctor ≫ 𝟙 _
    rw [T.map_id,id_comp,comp_id,t.unit])

def restrictTensor (t : IsBimonadHom f) (X Y : P.Algebra) :
    (R).obj X ⊗ (R).obj Y ≅ (R).obj (X ⊗ Y) :=
  Monad.Algebra.isoMk (Iso.refl (X.A ⊗ Y.A)) (by
    change T.map (𝟙 _) ≫ f.app _ ≫ δ P.toFunctor X.A Y.A ≫ (X.a ⊗ₘ Y.a) =
      (δ T.toFunctor X.A Y.A ≫ ((f.app X.A ≫ X.a) ⊗ₘ (f.app Y.A ≫ Y.a))) ≫ 𝟙 _
    rw [T.map_id,id_comp,comp_id,← assoc,t.tensor,assoc,tensorHom_comp_tensorHom])

def restrictCore (t : IsBimonadHom f) : (R).CoreMonoidal where
  εIso := restrictUnit t
  μIso := restrictTensor t
  μIso_hom_natural_left g X := by
    apply Monad.Algebra.Hom.ext
    exact (comp_id (g.f ▷ X.A)).trans (id_comp _).symm
  μIso_hom_natural_right X g := by
    apply Monad.Algebra.Hom.ext
    exact (comp_id (X.A ◁ g.f)).trans (id_comp _).symm
  associativity X Y Z := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 (X.A ⊗ Y.A) ▷ Z.A ≫ 𝟙 _ ≫ (α_ X.A Y.A Z.A).hom =
      (α_ _ _ _).hom ≫ X.A ◁ 𝟙 (Y.A ⊗ Z.A) ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (λ_ X.A).hom = 𝟙 (𝟙_ C) ▷ X.A ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (ρ_ X.A).hom = X.A ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

@[instance_reducible] def restrictMonoidal (t : IsBimonadHom f) : (R).Monoidal :=
  (restrictCore t).toMonoidal

variable {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)

@[instance_reducible] def quotientBimonad (t : IsBimonadHom f) : IsBimonad a.toMonad := by
  let := restrictMonoidal t
  let := a.leftAdjointOplaxMonoidal
  infer_instance

end CatLib.Bimonad.Cross
