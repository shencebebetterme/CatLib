/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:14:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Restriction

/-! # Cross products and cross quotients as inverse constructions on bimonads -/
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

open CategoryTheory.Adjunction

theorem roundTrip (T : Monad C) [IsBimonad T] : IsBimonadHom (adjToMonadIso T).hom where
  unit := (id_comp _).trans (comp_id _).symm
  tensor X Y := by
    change 𝟙 _ ≫ δ T.toFunctor X Y = (δ T.toFunctor X Y ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_comp,comp_id,id_tensorHom_id,comp_id]

/-- Proposition 4.11(a), with both comonoidal maps. -/
theorem productQuotient_bimonad {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ (R)) (t : IsBimonadHom f) :
    letI := quotientBimonad a t
    IsBimonadHom (productQuotient f a).hom := by
  let := restrictMonoidal t
  let := a.leftAdjointOplaxMonoidal
  let i : P.forget ≅ Monad.comparison a ⋙ a.toMonad.forget ⋙ T.forget := Iso.refl _
  have : i.hom.IsMonoidal := by
    constructor
    · change 𝟙 (𝟙_ C) ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
    · intro X Y
      change 𝟙 (X.A ⊗ Y.A) ≫ 𝟙 _ = (𝟙 X.A ⊗ₘ 𝟙 Y.A) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp
  exact (bimonadMap P.adj (T.adj.comp a.toMonad.adj) (Monad.comparison a) i).comp (roundTrip P)

variable (T) (Q : Monad T.Algebra) [IsBimonad Q]
local notation "J" => Monad.comparison (T.adj.comp Q.adj)

theorem inclusion_bimonad : IsBimonadHom (inclusion T Q) := by
  have t : IsBimonadHom (adjToMonadIso T).inv := by
    constructor
    · change 𝟙 _ ≫ η T.toFunctor ≫ 𝟙 _ = η T.toFunctor
      rw [id_comp,comp_id]
    · intro X Y
      change 𝟙 _ ≫ δ T.toFunctor X Y ≫ 𝟙 _ = δ T.toFunctor X Y ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      rw [id_comp,id_tensorHom_id]
  let i := Iso.refl (Q.forget ⋙ T.forget)
  have : i.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (Q.forget ⋙ T.forget)))
  exact t.comp (bimonadMap (T.adj.comp Q.adj) T.adj Q.forget i)

theorem restrictIso_monoidal :
    letI := restrictMonoidal (inclusion_bimonad T Q)
    (restrictIso T Q).hom.IsMonoidal := by
  let := restrictMonoidal (inclusion_bimonad T Q)
  constructor
  · apply Monad.Algebra.Hom.ext
    change 𝟙 (𝟙_ C) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  · intro X Y
    apply Monad.Algebra.Hom.ext
    change 𝟙 (X.A.A ⊗ Y.A.A) ≫ 𝟙 _ =
      (𝟙 X.A.A ⊗ₘ 𝟙 Y.A.A) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- Proposition 4.11(b), with both comonoidal maps. -/
theorem quotientProduct_bimonad [(J).IsEquivalence] {G : T.Algebra ⥤ (product T Q).Algebra}
    (b : G ⊣ Monad.algebraFunctorOfMonadHom (inclusion T Q)) :
    letI := quotientBimonad b (inclusion_bimonad T Q)
    IsBimonadHom (quotientProduct T Q b).hom := by
  let := restrictMonoidal (inclusion_bimonad T Q)
  let := b.leftAdjointOplaxMonoidal
  have := restrictIso_monoidal T Q
  exact (bimonadMap Q.adj b (J) (restrictIso T Q)).comp (roundTrip Q)

end CatLib.Bimonad.Cross
