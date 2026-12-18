/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:03:23 +08:00
-/
module

public import CatLib.CategoryTheory.MonadSections

/-! # Elements of a monad and endomorphisms of the forgetful functor -/

@[expose] public section
namespace CatLib.MonadAlgebras
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] {T : Monad C}

abbrev Element (T : Monad C) := 𝟭 C ⟶ T.toFunctor

namespace Element

variable (t u : Element T)

def sharp : T.forget ⟶ T.forget where
  app M := t.app M.A ≫ M.a
  naturality {M N} f := by
    change f.f ≫ t.app N.A ≫ N.a = (t.app M.A ≫ M.a) ≫ f.f
    exact (t.naturality_assoc f.f N.a).trans (by rw [f.h,Category.assoc])

def flat (n : T.forget ⟶ T.forget) : Element T where
  app X := T.η.app X ≫ n.app (T.free.obj X)
  naturality {X Y} f := by
    have e : T.map f ≫ n.app (T.free.obj Y) = n.app (T.free.obj X) ≫ T.map f :=
      n.naturality (T.free.map f)
    change f ≫ T.η.app Y ≫ _ = _
    rw [T.unit_naturality_assoc C f,e,Category.assoc]

@[simp] theorem flat_sharp : flat (sharp t) = t := by
  ext X
  change T.η.app X ≫ t.app (T.obj X) ≫ T.μ.app X = t.app X
  erw [t.naturality_assoc (T.η.app X),T.right_unit,Category.comp_id]
  rfl

@[simp] theorem sharp_flat (n : T.forget ⟶ T.forget) : sharp (flat n) = n := by
  ext M
  have e : M.a ≫ n.app M = n.app (T.free.obj M.A) ≫ M.a := n.naturality (action M)
  change (T.η.app M.A ≫ n.app (T.free.obj M.A)) ≫ M.a = _
  rw [Category.assoc,← e,M.unit_assoc]

def correspondence (T : Monad C) : Element T ≃ (T.forget ⟶ T.forget) :=
  ⟨sharp,flat,flat_sharp,sharp_flat⟩

def Central := ∀ X, t.app (T.obj X) ≫ T.μ.app X = T.map (t.app X) ≫ T.μ.app X

theorem central_iff : Central t ↔ ∀ M : T.Algebra,
    T.map ((sharp t).app M) ≫ M.a = M.a ≫ (sharp t).app M := by
  constructor
  · intro h M
    have e : M.a ≫ t.app M.A = t.app (T.obj M.A) ≫ T.map M.a := t.naturality M.a
    change T.map (t.app M.A ≫ M.a) ≫ M.a = M.a ≫ t.app M.A ≫ M.a
    rw [← Category.assoc M.a,e,Category.assoc,← M.assoc,← Category.assoc,h,
      T.map_comp,Category.assoc,Category.assoc,← M.assoc]
  · intro h X
    have e := congrArg (fun f => T.map (T.η.app X) ≫ f) (h (T.free.obj X))
    change T.map (T.η.app X) ≫ T.map ((sharp t).app (T.free.obj X)) ≫ T.μ.app X =
      T.map (T.η.app X) ≫ T.μ.app X ≫ _ at e
    erw [← T.map_comp_assoc,T.right_unit_assoc] at e
    change T.map ((flat (sharp t)).app X) ≫ _ = _ at e
    rw [flat_sharp] at e
    exact e.symm

def Inverse := ∀ X, t.app X ≫ u.app (T.obj X) ≫ T.μ.app X = T.η.app X

theorem inverse_iff : Inverse t u ↔ sharp t ≫ sharp u = 𝟙 _ := by
  constructor
  · intro h
    ext M
    have e : M.a ≫ u.app M.A = u.app (T.obj M.A) ≫ T.map M.a := u.naturality M.a
    change (t.app M.A ≫ M.a) ≫ u.app M.A ≫ M.a = 𝟙 _
    rw [Category.assoc,← Category.assoc M.a,e,Category.assoc,← M.assoc,
      ← Category.assoc _ (T.μ.app _),← Category.assoc,h,M.unit]
    rfl
  · intro h X
    have e := congrArg (fun n : T.forget ⟶ T.forget => T.η.app X ≫ n.app (T.free.obj X)) h
    erw [NatTrans.comp_app,← Category.assoc,NatTrans.id_app,Category.comp_id] at e
    change (flat (sharp t)).app X ≫ _ = _ at e
    rw [flat_sharp] at e
    exact e

def Invertible := ∃ w : Element T, Inverse t w ∧ Inverse w t

theorem invertible_iff : Invertible t ↔ IsIso (sharp t) := by
  constructor
  · rintro ⟨w,p,q⟩
    exact ⟨⟨sharp w,(inverse_iff _ _).mp p,(inverse_iff _ _).mp q⟩⟩
  · intro h
    refine ⟨flat (inv (sharp t)),?_⟩
    simp [inverse_iff]

def lift (p : Central t) : 𝟭 T.Algebra ⟶ 𝟭 T.Algebra where
  app M := ⟨(sharp t).app M,(central_iff t).mp p M⟩
  naturality _ _ f := by
    apply T.forget.map_injective
    exact (sharp t).naturality f

noncomputable def automorphism (p : Central t) (q : Invertible t) : 𝟭 T.Algebra ≅ 𝟭 T.Algebra := by
  let _ := (invertible_iff t).mp q
  let _ (M : T.Algebra) : IsIso ((lift t p).app M) := by
    let _ : IsIso (((lift t p).app M).f) := inferInstanceAs (IsIso ((sharp t).app M))
    exact T.algebra_iso_of_iso _
  let _ := NatIso.isIso_of_isIso_app (lift t p)
  exact asIso (lift t p)

def restrict (v : 𝟭 T.Algebra ≅ 𝟭 T.Algebra) : T.forget ⟶ T.forget :=
  Functor.whiskerRight v.hom T.forget

theorem restrict_central (v : 𝟭 T.Algebra ≅ 𝟭 T.Algebra) : Central (flat (restrict v)) := by
  rw [central_iff,sharp_flat]
  exact fun M => (v.hom.app M).h

theorem restrict_invertible (v : 𝟭 T.Algebra ≅ 𝟭 T.Algebra) : Invertible (flat (restrict v)) := by
  rw [invertible_iff,sharp_flat]
  exact inferInstanceAs (IsIso (Functor.whiskerRight v.hom T.forget))

end Element
end CatLib.MonadAlgebras
