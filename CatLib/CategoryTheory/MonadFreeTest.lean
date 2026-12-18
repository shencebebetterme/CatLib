/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:09:07 +08:00
-/
module

public import CatLib.CategoryTheory.MonadSections

/-! # Testing invertibility on free algebras

Bruguières–Lack–Virelizier, Lemma 2.19. The formula needs no general
coequalizers or preservation hypotheses.
-/

@[expose] public section
namespace CatLib.MonadAlgebras
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] {T : Monad C}
    {A B : C ⥤ D}

structure CarrierMap (T : Monad C) (A B : C ⥤ D) where
  app (M : T.Algebra) : A.obj M.A ⟶ B.obj M.A
  natural {M N : T.Algebra} (f : M ⟶ N) : A.map f.f ≫ app N = app M ≫ B.map f.f

namespace CarrierMap
variable (p : CarrierMap T A B)

@[reassoc]
theorem inverse_natural {M N : T.Algebra} (f : M ⟶ N) [IsIso (p.app M)] [IsIso (p.app N)] :
    B.map f.f ≫ inv (p.app N) = inv (p.app M) ≫ A.map f.f := by
  apply (cancel_epi (p.app M)).mp
  rw [IsIso.hom_inv_id_assoc,← Category.assoc,← p.natural,Category.assoc,
    IsIso.hom_inv_id,Category.comp_id]

variable [∀ X, IsIso (p.app (T.free.obj X))]

noncomputable def inverse (M : T.Algebra) : B.obj M.A ⟶ A.obj M.A :=
  B.map (T.η.app M.A) ≫ inv (p.app (T.free.obj M.A)) ≫ A.map M.a

theorem inverse_app (M : T.Algebra) : p.inverse M ≫ p.app M = 𝟙 _ := by
  have e : A.map M.a ≫ p.app M = p.app (T.free.obj M.A) ≫ B.map M.a := p.natural (action M)
  unfold inverse
  rw [Category.assoc,Category.assoc,e,IsIso.inv_hom_id_assoc,← B.map_comp,M.unit,B.map_id]

theorem app_inverse (M : T.Algebra) : p.app M ≫ p.inverse M = 𝟙 _ := by
  have l : A.map (T.η.app M.A) ≫ A.map M.a = 𝟙 _ := by
    rw [← A.map_comp,M.unit]
    simp
  let _ : IsSplitEpi (A.map M.a) := ⟨⟨A.map (T.η.app M.A),l⟩⟩
  apply (cancel_epi (A.map M.a)).mp
  have e : A.map M.a ≫ p.app M = p.app (T.free.obj M.A) ≫ B.map M.a := p.natural (action M)
  have d : B.map (T.map M.a) ≫ inv (p.app (T.free.obj M.A)) =
      inv (p.app (T.free.obj (T.obj M.A))) ≫ A.map (T.map M.a) :=
    p.inverse_natural (T.free.map M.a)
  have m : B.map (T.μ.app M.A) ≫ inv (p.app (T.free.obj M.A)) =
      inv (p.app (T.free.obj (T.obj M.A))) ≫ A.map (T.μ.app M.A) :=
    p.inverse_natural (action (T.free.obj M.A))
  unfold inverse
  rw [← Category.assoc,e,Category.assoc,← B.map_comp_assoc,T.unit_naturality C M.a,
    B.map_comp,Category.assoc,← Category.assoc (B.map (T.map M.a)),d,Category.assoc,
    ← A.map_comp,← M.assoc,A.map_comp,← Category.assoc _ (A.map (T.μ.app M.A)),
    ← m,Category.assoc,← B.map_comp_assoc,T.left_unit]
  change p.app (T.free.obj M.A) ≫ B.map (𝟙 (T.free.obj M.A).A) ≫
    inv (p.app (T.free.obj M.A)) ≫ A.map M.a = _
  simp

noncomputable def iso (M : T.Algebra) : A.obj M.A ≅ B.obj M.A :=
  ⟨p.app M,p.inverse M,p.app_inverse M,p.inverse_app M⟩

end CarrierMap

theorem isIso_of_free (p : T.forget ⋙ A ⟶ T.forget ⋙ B)
    [∀ X, IsIso (p.app (T.free.obj X))] : IsIso p := by
  let q : CarrierMap T A B := ⟨p.app,fun f => p.naturality f⟩
  let _ (X : C) : IsIso (q.app (T.free.obj X)) := inferInstanceAs (IsIso (p.app (T.free.obj X)))
  let _ (M : T.Algebra) : IsIso (p.app M) := (q.iso M).isIso_hom
  exact NatIso.isIso_of_isIso_app p

end CatLib.MonadAlgebras
