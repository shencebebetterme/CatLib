/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:59:06 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Basic

/-! # Extending module lineators to the Deligne product

The hom category of internal modules can use the lineators on pure
tensors. Every such lineator is the restriction of a unique invertible
2-cell between the two 1-cells out of the Deligne product. We account
for the comparison of `1 ⊠ F` on pure tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.InternalModule
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

section
variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
open scoped CategoryTheory.Prod

/-- Assemble the two separate naturality laws into a natural isomorphism on pairs. -/
def bifunctorLineator (L : C × M ⥤ M) (R : C × N ⥤ N) (F : M ⥤ N)
    (e : ∀ a x, R.obj (a, F.obj x) ≅ F.obj (L.obj (a, x)))
    (hl : ∀ {a b} (f : a ⟶ b) x, R.map (f ×ₘ 𝟙 (F.obj x)) ≫ (e b x).hom =
      (e a x).hom ≫ F.map (L.map (f ×ₘ 𝟙 x)))
    (hr : ∀ a {x y} (g : x ⟶ y), R.map (𝟙 a ×ₘ F.map g) ≫ (e a y).hom =
      (e a x).hom ≫ F.map (L.map (𝟙 a ×ₘ g))) :
    (𝟭 C).prod F ⋙ R ≅ L ⋙ F :=
  NatIso.ofComponents (fun p => e p.1 p.2) (by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨f, g⟩
    change R.map (f ×ₘ F.map g) ≫ (e b y).hom = (e a x).hom ≫ F.map (L.map (f ×ₘ g))
    have h₁ : f ×ₘ F.map g = (f ×ₘ 𝟙 (F.obj x)) ≫ (𝟙 b ×ₘ F.map g) := by simp
    have h₂ : f ×ₘ g = (f ×ₘ 𝟙 x) ≫ (𝟙 b ×ₘ g) := by simp
    rw [h₁, h₂, R.map_comp, L.map_comp, F.map_comp, Category.assoc, hr,
      ← Category.assoc, hl, Category.assoc])

end

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier]
    {P Q : InternalModule A} (F : P.external ⟶ Q.external)

/-- The underlying 1-cell of 2Vect. -/
def underlying : P.space ⟶ Q.space := (ModCat.forget _ _).obj F

/-- An intertwiner for the curried actions gives a comparison on pairs. -/
def fromCurried {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    (L : C × M ⥤ M) (R : C × N ⥤ N)
    [l : (Functor.curry.obj L ⋙ mopFunctor _).Monoidal]
    [r : (Functor.curry.obj R ⋙ mopFunctor _).Monoidal] :
    letI := actionOfMonoidalFunctorToEndofunctorMop (Functor.curry.obj L ⋙ mopFunctor _)
    letI := actionOfMonoidalFunctorToEndofunctorMop (Functor.curry.obj R ⋙ mopFunctor _)
    ∀ F : ModuleFunctor C M N, (𝟭 C).prod F.toFunctor ⋙ R ≅ L ⋙ F.toFunctor := by
  letI := actionOfMonoidalFunctorToEndofunctorMop (Functor.curry.obj L ⋙ mopFunctor _)
  letI := actionOfMonoidalFunctorToEndofunctorMop (Functor.curry.obj R ⋙ mopFunctor _)
  intro F
  exact bifunctorLineator L R F.toFunctor (μₗIso F.toFunctor)
    (fun f m => μₗ_naturality_left F.toFunctor f m)
    (fun a {_ _} g => μₗ_naturality_right F.toFunctor a g)

/-- The ordinary lineator written with the two restricted actions. -/
def restrictedLineator :
    (𝟭 A.carrier).prod F.obj.toFunctor ⋙ ((deligne A Q.space).tensor.obj ⋙ Q.act.obj) ≅
      ((deligne A P.space).tensor.obj ⋙ P.act.obj) ⋙ F.obj.toFunctor :=
  fromCurried ((deligne A P.space).tensor.obj ⋙ P.act.obj)
    ((deligne A Q.space).tensor.obj ⋙ Q.act.obj) (l := P.coherence) (r := Q.coherence) F.obj

/-- Restriction of the internal intertwiner, including the comparison
`(1 ⊠ F)(a ⊠ m) ≅ a ⊠ F(m)`. -/
def pureLineator :
    (deligne A P.space).tensor.obj ⋙ (tensorHom (𝟙 A) (underlying F) ≫ Q.act).obj ≅
    (deligne A P.space).tensor.obj ⋙ (P.act ≫ underlying F).obj :=
  (Functor.associator (deligne A P.space).tensor.obj
    (tensorHom (𝟙 A) (underlying F)).obj Q.act.obj).symm ≪≫
    Functor.isoWhiskerRight (tensorHomIso (𝟙 A) (underlying F)) Q.act.obj ≪≫
    Functor.associator ((𝟭 A.carrier).prod F.obj.toFunctor) (deligne A Q.space).tensor.obj
      Q.act.obj ≪≫ restrictedLineator F ≪≫
    Functor.associator (deligne A P.space).tensor.obj P.act.obj F.obj.toFunctor

/-- The global lineator `(1 ⊠ F) ≫ act_Q ≅ act_P ≫ F`. -/
def lineator :
    tensorHom (𝟙 A) (underlying F) ≫ Q.act ≅ P.act ≫ underlying F :=
  (tensorHomEquivalence A P.space Q.space).fullyFaithfulFunctor.preimageIso
    (ObjectProperty.isoMk _ (pureLineator F))

/-- The global lineator restricts to the given pure tensor formula. -/
theorem lineator_restrict :
    Functor.whiskerLeft (deligne A P.space).tensor.obj (lineator F).hom.hom =
      (pureLineator F).hom := by
  let E := tensorHomEquivalence A P.space Q.space
  let e : E.functor.obj (tensorHom (𝟙 A) (underlying F) ≫ Q.act) ≅
      E.functor.obj (P.act ≫ underlying F) := ObjectProperty.isoMk _ (pureLineator F)
  have h := congrArg InducedCategory.Hom.hom (E.fullyFaithfulFunctor.map_preimage e.hom)
  exact h

/-- A 2-cell on the Deligne product with the specified components is unique. -/
theorem lineator_unique
    (e : tensorHom (𝟙 A) (underlying F) ≫ Q.act ≅ P.act ≫ underlying F)
    (h : Functor.whiskerLeft (deligne A P.space).tensor.obj e.hom.hom =
      (pureLineator F).hom) : e = lineator F := by
  apply Iso.ext
  apply (tensorHomEquivalence A P.space Q.space).fullyFaithfulFunctor.map_injective
  exact ObjectProperty.hom_ext _ (h.trans (lineator_restrict F).symm)

end CatLib.TwoCategory.TwoVect.InternalModule
