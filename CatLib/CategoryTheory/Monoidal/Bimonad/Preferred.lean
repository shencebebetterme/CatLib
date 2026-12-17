/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:30:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Compatible
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness

/-! # Preferred duals of bimonad algebras -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Compatible
theorem transportSecond {X Y Z : C} [p : ExactPairing X Y] [q : ExactPairing X Z]
    {F : C ⥤ C} [F.OplaxMonoidal] {a : F.obj X ⟶ X} {b : F.obj Y ⟶ Y}
    (h : Compatible F a b) : ∃ c : F.obj Z ⟶ Z, Compatible F a c := by
  obtain ⟨e,⟨cup,cap⟩,_⟩ := existsUnique_rightDualIso p q
  change η_ X Y ≫ X ◁ e.hom = η_ X Z at cup
  change e.hom ▷ X ≫ ε_ X Z = ε_ X Y at cap
  let c := F.map e.inv ≫ b ≫ e.hom
  have hc : F.map e.hom ≫ c = b ≫ e.hom := by simp [c,← F.map_comp_assoc]
  refine ⟨c,?_,?_⟩
  · apply (cancel_epi (F.map (e.hom ▷ X))).mp
    rw [← F.map_comp_assoc,cap,h.ev,← δ_natural_left_assoc,whiskerRight_comp_tensorHom_assoc,
      hc,← tensorHom_comp_whiskerRight_assoc,cap]
  · rw [← cup,Functor.map_comp,Category.assoc,← δ_natural_right_assoc,
      whiskerLeft_comp_tensorHom,hc,← tensorHom_comp_whiskerLeft,← Category.assoc _ _ (_ ◁ e.hom),
      ← Category.assoc,h.coev,Category.assoc]

theorem transportFirst {X Y Z : C} [p : ExactPairing Y X] [q : ExactPairing Z X]
    {F : C ⥤ C} [F.OplaxMonoidal] {a : F.obj X ⟶ X} {b : F.obj Y ⟶ Y}
    (h : Compatible F b a) : ∃ c : F.obj Z ⟶ Z, Compatible F c a := by
  obtain ⟨e,⟨cup,cap⟩,_⟩ := existsUnique_leftDualIso p q
  change η_ Y X ≫ e.hom ▷ X = η_ Z X at cup
  change X ◁ e.hom ≫ ε_ Z X = ε_ Y X at cap
  let c := F.map e.inv ≫ b ≫ e.hom
  have hc : F.map e.hom ≫ c = b ≫ e.hom := by simp [c,← F.map_comp_assoc]
  refine ⟨c,?_,?_⟩
  · apply (cancel_epi (F.map (X ◁ e.hom))).mp
    rw [← F.map_comp_assoc,cap,h.ev,← δ_natural_right_assoc,whiskerLeft_comp_tensorHom_assoc,
      hc,← tensorHom_comp_whiskerLeft_assoc,cap]
  · rw [← cup,Functor.map_comp,Category.assoc,← δ_natural_left_assoc,
      whiskerRight_comp_tensorHom,hc,← tensorHom_comp_whiskerRight,← Category.assoc _ _ (e.hom ▷ _),
      ← Category.assoc,h.coev,Category.assoc]

variable {T : Monad C} [IsBimonad T] (M N : T.Algebra)

@[instance_reducible]
def underlying [ExactPairing M N] : ExactPairing M.A N.A where
  coevaluation' := (η_ M N).f
  evaluation' := (ε_ M N).f
  coevaluation_evaluation' := by
    have e := congrArg (T.forget.map) (ExactPairing.coevaluation_evaluation M N)
    change (𝟙 N.A ⊗ₘ (η_ M N).f) ≫ (α_ _ _ _).inv ≫ ((ε_ M N).f ⊗ₘ 𝟙 N.A) =
      (ρ_ _).hom ≫ (λ_ _).inv at e
    simpa only [id_tensorHom,tensorHom_id] using e
  evaluation_coevaluation' := by
    have e := congrArg (T.forget.map) (ExactPairing.evaluation_coevaluation M N)
    change ((η_ M N).f ⊗ₘ 𝟙 M.A) ≫ (α_ _ _ _).hom ≫ (𝟙 M.A ⊗ₘ (ε_ M N).f) =
      (λ_ _).hom ≫ (ρ_ _).inv at e
    simpa only [id_tensorHom,tensorHom_id] using e

theorem ofPairing [ExactPairing M N] :
    let _ := underlying M N
    Compatible T.toFunctor M.a N.a := by
  let _ := underlying M N
  exact ⟨(ε_ M N).h.trans (Category.assoc (δ T.toFunctor N.A M.A) (N.a ⊗ₘ M.a) (ε_ M N).f),
    (η_ M N).h⟩

theorem right_iff [HasRightDual M.A] : Nonempty (HasRightDual M) ↔
    ∃! b : T.obj (M.Aᘁ) ⟶ M.Aᘁ, Compatible T.toFunctor M.a b := by
  constructor
  · rintro ⟨d⟩
    let _ := underlying M (Mᘁ)
    obtain ⟨b,h⟩ := (ofPairing M (Mᘁ)).transportSecond (Z := M.Aᘁ)
    exact ⟨b,h,fun _ k => k.right_unique h⟩
  · rintro ⟨b,h,_⟩
    exact ⟨@HasRightDual.mk _ _ _ M (second M h) (@lift C _ _ T _ M (second M h)
      (inferInstanceAs (ExactPairing M.A (M.Aᘁ))) h)⟩

theorem left_iff [HasLeftDual M.A] : Nonempty (HasLeftDual M) ↔
    ∃! a : T.obj (ᘁM.A) ⟶ ᘁM.A, Compatible T.toFunctor a M.a := by
  constructor
  · rintro ⟨d⟩
    let _ := underlying (ᘁM) M
    obtain ⟨a,h⟩ := (ofPairing (ᘁM) M).transportFirst (Z := ᘁM.A)
    exact ⟨a,h,fun _ k => k.left_unique h⟩
  · rintro ⟨a,h,_⟩
    exact ⟨@HasLeftDual.mk _ _ _ M (first M h) (@lift C _ _ T _ (first M h) M
      (inferInstanceAs (ExactPairing (ᘁM.A) M.A)) h)⟩

variable {M N}

theorem right_natural [HasRightDual M.A] [HasRightDual N.A]
    {a : T.obj (M.Aᘁ) ⟶ M.Aᘁ} {b : T.obj (N.Aᘁ) ⟶ N.Aᘁ}
    (h : Compatible T.toFunctor M.a a) (k : Compatible T.toFunctor N.a b) (f : M ⟶ N) :
    T.map (f.fᘁ) ≫ a = b ≫ f.fᘁ := by
  let d : HasRightDual M := @HasRightDual.mk _ _ _ M (second M h) (@lift C _ _ T _ M
    (second M h) (inferInstanceAs (ExactPairing M.A (M.Aᘁ))) h)
  let e : HasRightDual N := @HasRightDual.mk _ _ _ N (second N k) (@lift C _ _ T _ N
    (second N k) (inferInstanceAs (ExactPairing N.A (N.Aᘁ))) k)
  have eq : (fᘁ).f = f.fᘁ := by
    change (ρ_ (N.Aᘁ)).inv ≫ (𝟙 _ ⊗ₘ η_ M.A (M.Aᘁ)) ≫ (𝟙 _ ⊗ₘ (f.f ⊗ₘ 𝟙 (M.Aᘁ))) ≫
      (α_ _ _ _).inv ≫ (ε_ N.A (N.Aᘁ) ⊗ₘ 𝟙 _) ≫ (λ_ _).hom = _
    simp only [id_tensorHom,tensorHom_id,rightAdjointMate]
  rw [← eq]
  exact (fᘁ).h

theorem left_natural [HasLeftDual M.A] [HasLeftDual N.A]
    {a : T.obj (ᘁM.A) ⟶ ᘁM.A} {b : T.obj (ᘁN.A) ⟶ ᘁN.A}
    (h : Compatible T.toFunctor a M.a) (k : Compatible T.toFunctor b N.a) (f : M ⟶ N) :
    T.map (ᘁf.f) ≫ a = b ≫ ᘁf.f := by
  let d : HasLeftDual M := @HasLeftDual.mk _ _ _ M (first M h) (@lift C _ _ T _ (first M h)
    M (inferInstanceAs (ExactPairing (ᘁM.A) M.A)) h)
  let e : HasLeftDual N := @HasLeftDual.mk _ _ _ N (first N k) (@lift C _ _ T _ (first N k)
    N (inferInstanceAs (ExactPairing (ᘁN.A) N.A)) k)
  have eq : (ᘁf).f = ᘁf.f := by
    change (λ_ (ᘁN.A)).inv ≫ (η_ (ᘁM.A) M.A ⊗ₘ 𝟙 _) ≫ ((𝟙 (ᘁM.A) ⊗ₘ f.f) ⊗ₘ 𝟙 _) ≫
      (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ ε_ (ᘁN.A) N.A) ≫ (ρ_ _).hom = _
    simp only [id_tensorHom,tensorHom_id,leftAdjointMate]
  rw [← eq]
  exact (ᘁf).h

end Compatible
end CatLib.Bimonad
