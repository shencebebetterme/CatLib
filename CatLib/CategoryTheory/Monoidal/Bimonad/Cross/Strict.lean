/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:07:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Product
public import Mathlib.CategoryTheory.IsoCat

/-! # Strict comparison for algebraic forgetful functors -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D E : Type*} [Category.{v} D] [Category.{v} E]

/-- A morphism over an identity forces equality of the structures. -/
def Separated (U : D ⥤ C) : Prop :=
  ∀ {M N : D} (f : M ⟶ N) (h : U.obj M = U.obj N), U.map f = eqToHom h → M = N

/-- Transport of structure along an arbitrary underlying isomorphism. -/
def Reindex (U : D ⥤ C) : Prop :=
  ∀ (M : D) {X : C} (i : U.obj M ≅ X), ∃ N : D, ∃ h : U.obj N = X,
    ∃ g : M ⟶ N, U.map g ≫ eqToHom h = i.hom

theorem separated (T : Monad C) : Separated T.forget := by
  rintro ⟨X,a,ha,ha'⟩ ⟨Y,b,hb,hb'⟩ f h t
  change X = Y at h
  subst Y
  have w : T.map f.f ≫ b = a ≫ f.f := f.h
  change f.f = 𝟙 X at t
  rw [t,T.map_id,id_comp,comp_id] at w
  subst b
  rfl

theorem reindex (T : Monad C) : Reindex T.forget := by
  intro M X i
  let N : T.Algebra := {
    A := X
    a := T.map i.inv ≫ M.a ≫ i.hom
    unit := by
      erw [← T.unit_naturality_assoc C,M.unit_assoc,i.inv_hom_id]
    assoc := by
      erw [T.map_comp,T.map_comp,assoc,assoc,← T.map_comp_assoc i.hom i.inv,i.hom_inv_id,
        T.map_id,id_comp,← M.assoc_assoc,T.mu_naturality_assoc C] }
  have t : T.map i.hom ≫ N.a = M.a ≫ i.hom := by
    change T.map i.hom ≫ T.map i.inv ≫ M.a ≫ i.hom = _
    rw [← T.map_comp_assoc,i.hom_inv_id,T.map_id,id_comp]
  exact ⟨N,rfl,⟨i.hom,t⟩,comp_id _⟩

theorem Separated.comp {U : D ⥤ C} {V : E ⥤ D} [U.Faithful]
    (p : Separated V) (q : Separated U) : Separated (V ⋙ U) := by
  intro M N f h t
  have w := q (V.map f) h t
  exact p f w (U.map_injective (by rw [eqToHom_map]; exact t))

theorem Reindex.comp {U : D ⥤ C} {V : E ⥤ D}
    [U.ReflectsIsomorphisms] (p : Reindex V) (q : Reindex U) : Reindex (V ⋙ U) := by
  intro M X i
  obtain ⟨Y,h,g,hg⟩ := q (V.obj M) i
  have : IsIso (U.map g) := by
    subst X
    rw [eqToHom_refl,comp_id] at hg
    rw [hg]
    infer_instance
  have : IsIso g := isIso_of_reflects_iso g U
  obtain ⟨N,k,f,hf⟩ := p M (asIso g)
  refine ⟨N,(congrArg U.obj k).trans h,f,?_⟩
  change U.map (V.map f) ≫ _ = _
  rw [← hg,← show V.map f ≫ eqToHom k = g from hf,U.map_comp,eqToHom_map,assoc,eqToHom_trans]

theorem reindex_of_comp {U : D ⥤ C} {V : E ⥤ D} [U.Faithful]
    (p : Reindex (V ⋙ U)) (q : Separated U) : Reindex V := by
  intro M X i
  obtain ⟨N,h,g,t⟩ := p M (U.mapIso i)
  change U.map (V.map g) ≫ eqToHom h = U.map i.hom at t
  have w : V.obj N = X := by
    symm
    apply q (i.inv ≫ V.map g) h.symm
    rw [U.map_comp,← cancel_mono (eqToHom h),assoc,t,← U.map_comp,i.inv_hom_id,
      U.map_id,eqToHom_trans]
    rfl
  refine ⟨N,w,g,U.map_injective ?_⟩
  rw [U.map_comp,eqToHom_map]
  exact t

theorem strict {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U)
    [(Monad.comparison a).IsEquivalence] (p : Separated U) (q : Reindex U) :
    (Monad.comparison a).IsIso := by
  let K := Monad.comparison a
  let V := a.toMonad.forget
  refine { bijective_obj := ⟨?_,?_⟩ }
  · intro M N h
    apply p (K.preimage (eqToHom h)) (congrArg V.obj h)
    change V.map (K.map (K.preimage (eqToHom h))) = _
    rw [K.map_preimage,eqToHom_map]
  · intro X
    let M := K.objPreimage X
    let i : K.obj M ≅ X := K.objObjPreimageIso X
    obtain ⟨N,h,g,t⟩ := q M (V.mapIso i)
    refine ⟨N,?_⟩
    symm
    apply separated a.toMonad (i.inv ≫ K.map g) h.symm
    rw [V.map_comp,← cancel_mono (eqToHom h),assoc]
    change V.map i.inv ≫ U.map g ≫ eqToHom h = _
    rw [t,eqToHom_trans]
    exact (V.mapIso i).inv_hom_id

/-- Proposition 4.3. -/
theorem product_iso (T : Monad C) (Q : Monad T.Algebra) (p : PreservesReflexive Q.toFunctor) :
    (Monad.comparison (T.adj.comp Q.adj)).IsIso := by
  have := comparison T Q p
  exact strict _ (Separated.comp (separated Q) (separated T))
    (Reindex.comp (reindex Q) (reindex T))

variable {T P : Monad C} (f : T ⟶ P)

theorem quotient_iso {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f) :
    (Monad.comparison a).IsIso := by
  have := monadic f a
  apply strict a
  · intro M N g h t
    apply separated P g (congrArg T.forget.obj h)
    exact (congrArg T.forget.map t).trans (eqToHom_map T.forget h)
  · exact reindex_of_comp (U := T.forget) (reindex P) (separated T)

end CatLib.Bimonad.Cross
