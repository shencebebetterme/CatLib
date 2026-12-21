/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:57:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Reversal
public import CatLib.CategoryTheory.Monoidal.Bimonad.PreHopf

/-! # Left Hopf modules and descent

Theorem 6.11 and Remark 6.12 of Bruguières, Lack and Virelizier. The
quasi-inverse is realized by a natural family of coinvariant equalizers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Category Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace RightModule
variable (T : Monad C) [IsBimonad T] [(free T).IsEquivalence]

/-- The equalizer inclusions for the inverse of induction. -/
def inclusion : (free T).inv ⟶ forget T ⋙ T.forget where
  app M := T.η.app _ ≫ ((free T).asEquivalence.counitIso.app M).hom.map.f
  naturality {M N} f := by
    let G := (free T).inv
    let e := (free T).asEquivalence.counitIso
    have h : T.map (G.map f) ≫ (e.app N).hom.map.f = (e.app M).hom.map.f ≫ f.map.f :=
      congrArg (fun g => g.map.f) (e.hom.naturality f)
    change G.map f ≫ T.η.app _ ≫ (e.app N).hom.map.f =
      (T.η.app _ ≫ (e.app M).hom.map.f) ≫ f.map.f
    erw [← assoc,T.unit_naturality,assoc,h,assoc]
    rfl

theorem inverse_equalizes (M : RightModule T) :
    (inclusion T).app M ≫ M.ρ.f = (inclusion T).app M ≫ trivial T M.obj.A :=
  (ofIso ((free T).asEquivalence.counitIso.app M)).eq

def inverse_limit (M : RightModule T) :
    IsLimit (Fork.ofι _ (inverse_equalizes T M)) :=
  (ofIso ((free T).asEquivalence.counitIso.app M)).limit

omit [(free T).IsEquivalence] in
theorem expanded : HasPreserved T ↔ ∀ M : RightModule T, ∃ (Y : C) (i : Y ⟶ M.obj.A)
    (h : i ≫ M.ρ.f = i ≫ trivial T M.obj.A),
    Nonempty (IsLimit (Fork.ofι i h)) ∧
    Nonempty (IsLimit (Fork.ofι (T.map i) (by rw [← T.map_comp,← T.map_comp,h]) :
      Fork (T.map M.ρ.f) (T.map (trivial T M.obj.A)))) := by
  constructor
  · intro a M
    obtain ⟨c,t⟩ := a M
    exact ⟨c.X,c.i,c.eq,⟨c.limit⟩,t⟩
  · intro a M
    obtain ⟨Y,i,p,⟨l⟩,t⟩ := a M
    exact ⟨⟨Y,i,p,l⟩,t⟩

end RightModule

variable (T : Monad C) [IsBimonad T]

def LeftPreHopf := ∀ X, IsIso (leftFusion T (𝟙_ C) X)

theorem leftPreHopf_iff :
    LeftPreHopf T ↔ @RightPreHopf C _ (tensorReversal C) T (cop T) :=
  (@rightPreHopf_iff C _ (tensorReversal C) T (cop T)).symm

/-- In reversed tensor order the coaction has target T(𝟙) ⊗ M. -/
abbrev LeftModule := @RightModule C _ (tensorReversal C) T (cop T)

namespace LeftModule

abbrev free : C ⥤ LeftModule T :=
  @RightModule.free C _ (tensorReversal C) T (cop T)

abbrev algebra (M : LeftModule T) : T.Algebra :=
  @RightModule.obj C _ (tensorReversal C) T (cop T) M

local notation "K" => T.free.obj (𝟙_ C)

def ρ (M : LeftModule T) : algebra T M ⟶ K ⊗ algebra T M :=
  @RightModule.ρ C _ (tensorReversal C) T (cop T) M

def Δ : K ⟶ K ⊗ K := T.free.map (λ_ (𝟙_ C)).inv ≫ δ T.free (𝟙_ C) (𝟙_ C)

def ofCoaction (M : T.Algebra) (r : M ⟶ K ⊗ M)
    (c : r ≫ η T.free ▷ M ≫ (λ_ M).hom = 𝟙 _)
    (a : r ≫ Δ T ▷ M = r ≫ K ◁ r ≫ (α_ _ _ _).inv) : LeftModule T :=
  @RightModule.mk C _ (tensorReversal C) T (cop T) M r c a

theorem counit (M : LeftModule T) :
    ρ T M ≫ η T.free ▷ algebra T M ≫ (λ_ _).hom = 𝟙 _ :=
  @RightModule.counit C _ (tensorReversal C) T (cop T) M

theorem coassoc (M : LeftModule T) :
    ρ T M ≫ Δ T ▷ algebra T M = ρ T M ≫ K ◁ ρ T M ≫ (α_ _ _ _).inv :=
  @RightModule.coassoc C _ (tensorReversal C) T (cop T) M

def coact (M : LeftModule T) : (algebra T M).A ⟶ T.obj (𝟙_ C) ⊗ (algebra T M).A :=
  (@RightModule.ρ C _ (tensorReversal C) T (cop T) M).f

theorem free_coact (X : C) :
    coact T ((free T).obj X) = T.map (λ_ X).inv ≫ δ T.toFunctor (𝟙_ C) X := rfl

def unitMap (X : C) : X ⟶ T.obj (𝟙_ C) ⊗ X :=
  (λ_ X).inv ≫ T.η.app (𝟙_ C) ▷ X

def HasPreserved := ∀ M : LeftModule T, ∃ (Y : C) (i : Y ⟶ (algebra T M).A)
    (h : i ≫ coact T M = i ≫ unitMap T (algebra T M).A),
    Nonempty (IsLimit (Fork.ofι i h)) ∧
    Nonempty (IsLimit (Fork.ofι (T.map i) (by rw [← T.map_comp,← T.map_comp,h]) :
      Fork (T.map (coact T M)) (T.map (unitMap T (algebra T M).A))))

theorem fundamental_pre (h : LeftPreHopf T) :
    (free T).IsEquivalence ↔ T.toFunctor.ReflectsIsomorphisms ∧ HasPreserved T := by
  exact (@RightModule.fundamental_pre C _ (tensorReversal C) T (cop T)
    ((leftPreHopf_iff T).mp h)).trans (and_congr Iff.rfl
      (@RightModule.expanded C _ (tensorReversal C) T (cop T)))

variable [(free T).IsEquivalence]

abbrev inclusion := @RightModule.inclusion C _ (tensorReversal C) T (cop T) inferInstance

theorem inverse_equalizes (M : LeftModule T) :
    (inclusion T).app M ≫ coact T M = (inclusion T).app M ≫ unitMap T (algebra T M).A :=
  @RightModule.inverse_equalizes C _ (tensorReversal C) T (cop T) inferInstance M

def inverse_limit (M : LeftModule T) :
    IsLimit (Fork.ofι _ (inverse_equalizes T M)) :=
  @RightModule.inverse_limit C _ (tensorReversal C) T (cop T) inferInstance M

end LeftModule
end CatLib.Bimonad
