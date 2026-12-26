/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.WittVertices.PositiveGray
public import CatLib.TwoCategory.Classification.WittVertices.WordEval

@[expose] public section
open CatLib
/-! # Strict functors on positive words -/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter CatLib.TwoCategory
  CatLib.TwoCategory.LinearTwoCat

namespace CatLib.HigherCategory.MultifusionClassification.WittVertices

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Evaluation of words -/

section Extension

/-- Evaluation of positive words as a 2-functor. -/
noncomputable def wordFun {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [CatLib.AdmitsMultifusion k C] {B : LinearTwoCat.{w, u} k} {y : B} (F : C ⥤ (y ⟶ y)) [F.Monoidal]
    [F.Additive] [F.Linear k] : LinearTwoFun (positiveTwoCat C k) B (fun _ => y) where
  map _ _ := (positive C).ι ⋙ eval F
  linear _ _ := by
    have h : (eval F).Additive := Functor.additive_of_iso (evalIso F)
    have h' : (eval F).Linear k := ⟨fun g r => by
      change _ ≫ F.map (r • g.hom) ≫ _ = r • (_ ≫ F.map g.hom ≫ _)
      exact ((congrArg (fun t => _ ≫ t ≫ _) (F.map_smul r g.hom)).trans
        (congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ r _ _))).trans (Linear.comp_smul _ _ _ _ r _)⟩
    exact ⟨inferInstanceAs ((positive C).ι ⋙ eval F).Additive,
      inferInstanceAs (((positive C).ι ⋙ eval F).Linear k)⟩
  map_id _ := rfl
  map_comp p q := evalObj_append F _ _
  map_whiskerLeft p _ _ θ := eval_whiskerLeft F p.obj θ.hom
  map_whiskerRight η q := eval_whiskerRight F η.hom q.obj

variable {B : Type u₂} [Bicategory.{v₁, v₂} B] [Bicategory.Strict B] {y : B} (F : C ⥤ (y ⟶ y))
  [F.Monoidal]

/-- The word of one letter is evaluated to the value of the letter. -/
noncomputable def singleWordIso : single C ⋙ (positive C).ι ⋙ eval F ≅ F :=
  Functor.isoWhiskerLeft (single C)
      (Functor.isoWhiskerLeft (positive C).ι (evalIso F).symm ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleForgetIso C) F ≪≫
    F.leftUnitor

instance singleWordIso_isMonoidal : NatTrans.IsMonoidal (singleWordIso F).hom := by
  unfold singleWordIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The word of one letter is evaluated, on the nose, to the value of the letter. -/
theorem singleWord_obj (a : C) :
    (single C ⋙ (positive C).ι ⋙ eval F).obj a = F.obj a :=
  Category.comp_id (F.obj a)

/-- The components of the evaluation of a word of one letter are identifications. -/
theorem singleWordIso_app (a : C) :
    (singleWordIso F).hom.app a = eqToHom (singleWord_obj F a) := by
  change ((MonoidalCategoryStruct.whiskerLeft (F.obj a)
      (Functor.LaxMonoidal.ε F) ≫ Functor.LaxMonoidal.μ F a (𝟙_ C)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        F.map (ρ_ a).hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  refine (Functor.LaxMonoidal.right_unitality F a).symm.trans ?_
  exact congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso _)

end Extension

/-! ### Strict monoidal functors -/

section Strict

variable {D E E' : Type*} [Category D] [MonoidalCategory D] [Category E] [MonoidalCategory E]
  [Category E'] [MonoidalCategory E']

/-- A monoidal functor is strict when its structure morphisms are identifications. -/
def IsStrictFunctor (P : D ⥤ E) [P.Monoidal] : Prop :=
  (∃ p, Functor.LaxMonoidal.ε P = eqToHom p) ∧ ∀ v v', ∃ p, Functor.LaxMonoidal.μ P v v' = eqToHom p

variable {P Q : PositiveWord C ⥤ E} [P.Monoidal] [Q.Monoidal]

/-- A monoidal isomorphism of strict monoidal functors on positive words consists of identifications
if it does so at words of one letter. -/
theorem exists_app_eq_eqToHom (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q) (θ : P ≅ Q)
    [NatTrans.IsMonoidal θ.hom] (h₀ : ∀ a, ∃ p, θ.hom.app ((single C).obj a) = eqToHom p)
    (v : PositiveWord C) : ∃ p, θ.hom.app v = eqToHom p := by
  obtain ⟨⟨l⟩, hl⟩ := v
  induction l with
  | nil =>
    obtain ⟨p, hp⟩ := hP.1
    obtain ⟨q, hq⟩ := hQ.1
    have e := NatTrans.IsMonoidal.unit (τ := θ.hom)
    rw [hp, hq] at e
    exact ⟨p.symm.trans q, ((eqToHom_comp_iff p _ _).1 e).trans (eqToHom_trans _ _)⟩
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    obtain rfl : b = true := hl (a, b) List.mem_cons_self
    let v : PositiveWord C := ⟨⟨l⟩, fun y hy => hl y (List.mem_cons_of_mem _ hy)⟩
    change ∃ p, θ.hom.app ((single C).obj a ⊗ v) = eqToHom p
    obtain ⟨p, hp⟩ := hP.2 ((single C).obj a) v
    obtain ⟨q, hq⟩ := hQ.2 ((single C).obj a) v
    obtain ⟨r, hr⟩ := h₀ a
    obtain ⟨s, hs⟩ := ih v.property
    have e := NatTrans.IsMonoidal.tensor (τ := θ.hom) ((single C).obj a) v
    rw [hp, hq, hr, show θ.hom.app v = eqToHom s from hs, MonoidalCategory.tensorHom_def,
      MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom, eqToHom_trans,
      eqToHom_trans] at e
    exact ⟨_, ((eqToHom_comp_iff p _ _).1 e).trans (eqToHom_trans _ _)⟩

/-- Strict monoidal functors with monoidally isomorphic values on words of one letter, by
identifications, agree on all positive words. -/
theorem functor_eq_of_single (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q)
    (θ₀ : single C ⋙ P ≅ single C ⋙ Q) [NatTrans.IsMonoidal θ₀.hom]
    (h₀ : ∀ a, ∃ p, θ₀.hom.app a = eqToHom p) : P = Q := by
  let u := singleUnitIso C
  let θ : P ≅ Q :=
    P.leftUnitor.symm ≪≫ Functor.isoWhiskerRight u _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (forgetPositive C) θ₀ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight u.symm _ ≪≫ Q.leftUnitor
  have hm : NatTrans.IsMonoidal θ.hom := by
    simp only [θ, u, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  have hsingle : ∀ a, θ.hom.app ((single C).obj a) = θ₀.hom.app a := fun a => by
    have hu : u.hom.app ((single C).obj a) = (single C).map (ρ_ a).inv :=
      ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
        change (ρ_ (a ⊗ 𝟙_ C)).inv = (ρ_ a).hom ≫ (ρ_ a).inv ≫ (ρ_ (a ⊗ 𝟙_ C)).inv
        simp))
    have hu' : u.inv.app ((single C).obj a) = (single C).map (ρ_ a).hom :=
      ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
        change (ρ_ (a ⊗ 𝟙_ C)).hom = (ρ_ (a ⊗ 𝟙_ C)).hom ≫ (ρ_ a).hom ≫ (ρ_ a).inv
        simp))
    have n := θ₀.hom.naturality (ρ_ a).inv
    change 𝟙 _ ≫ P.map (u.hom.app _) ≫ 𝟙 _ ≫
      θ₀.hom.app ((forgetPositive C).obj ((single C).obj a)) ≫ 𝟙 _ ≫
      Q.map (u.inv.app _) ≫ 𝟙 _ = _
    rw [hu, hu']
    simp only [Category.id_comp, Category.comp_id]
    change (single C ⋙ P).map (ρ_ a).inv ≫ θ₀.hom.app (a ⊗ 𝟙_ C) ≫
      (single C ⋙ Q).map (ρ_ a).hom = _
    rw [← Category.assoc, n, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have all := exists_app_eq_eqToHom hP hQ θ fun a => by
    rw [hsingle]
    exact h₀ a
  refine CategoryTheory.Functor.ext (fun v => (all v).choose) fun v v' m => ?_
  obtain ⟨p, hp⟩ := all v
  obtain ⟨q, hq⟩ := all v'
  have n := θ.hom.naturality m
  rw [hp, hq] at n
  rw [← Category.assoc, ← comp_eqToHom_iff q]
  exact n

end Strict

end CatLib.HigherCategory.MultifusionClassification.WittVertices
