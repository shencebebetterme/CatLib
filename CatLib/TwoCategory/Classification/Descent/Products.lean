/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Linear.Additive
public import CatLib.TwoCategory.Sums.Functor
public import CatLib.TwoCategory.Classification.GrayCat

@[expose] public section
/-!
# Products of finite families of objects of linear 2-categories

Direct sums of objects of a linear 2-category are products, and strict linear 2-functors preserve
them.

## Main definitions

* `AreJointlyFaithful π`: composition with the 1-morphisms `π` is faithful;
* `AreProjections π`: the 1-morphisms `π` to a family of objects are the projections of a product.
-/

universe w v v₁ u

open CategoryTheory Bicategory Limits CatLib.TwoCategory

namespace CatLib.HigherCategory

section

variable {B : Type u} [Bicategory.{w, v} B] {I J : Type*} {L : I → B} {M : J → B} {x y : B}

/-- Composition with a family of 1-morphisms is faithful on 2-morphisms. -/
def AreJointlyFaithful (π : ∀ s, x ⟶ L s) : Prop :=
  ∀ {a : B} {f g : a ⟶ x} {η θ : f ⟶ g}, (∀ s, η ▷ π s = θ ▷ π s) → η = θ

/-- The 1-morphisms to a family of objects are the projections of a product. -/
structure AreProjections (π : ∀ s, x ⟶ L s) : Prop where
  /-- They are jointly faithful on 2-morphisms. -/
  ext : AreJointlyFaithful π
  /-- They are jointly full on isomorphisms. -/
  exists_iso {a : B} {f g : a ⟶ x} (γ : ∀ s, f ≫ π s ≅ g ≫ π s) :
    ∃ η : f ≅ g, ∀ s, η.hom ▷ π s = (γ s).hom
  /-- Families of 1-morphisms factor. -/
  exists_lift {a : B} (ρ : ∀ s, a ⟶ L s) : ∃ f : a ⟶ x, ∀ s, Nonempty (f ≫ π s ≅ ρ s)

namespace AreProjections

/-- The index set may be replaced. -/
theorem of_comp (e : J ≃ I) {π : ∀ s, x ⟶ L s} (h : AreProjections fun j => π (e j)) :
    AreProjections π where
  ext h' := h.ext fun j => h' (e j)
  exists_iso γ := by
    obtain ⟨η, hη⟩ := h.exists_iso fun j => γ (e j)
    exact ⟨η, e.surjective.forall.2 hη⟩
  exists_lift ρ := by
    obtain ⟨f, hf⟩ := h.exists_lift fun j => ρ (e j)
    exact ⟨f, e.surjective.forall.2 hf⟩

/-- 1-morphisms of products that are compatible with equivalences of the factors are
equivalences. -/
theorem isEquivalence {π : ∀ s, x ⟶ L s} {ρ : ∀ t, y ⟶ M t} (hπ : AreProjections π)
    (hρ : AreProjections ρ) (σ : I ≃ J) (e : ∀ s, L s ⟶ M (σ s))
    (he : ∀ s, Bicategory.IsEquivalence (e s)) (f : x ⟶ y)
    (n : ∀ s, Nonempty (π s ≫ e s ≅ f ≫ ρ (σ s))) : Bicategory.IsEquivalence f := by
  choose e' u c using he
  obtain ⟨g, hg⟩ := hπ.exists_lift fun s => ρ (σ s) ≫ e' s
  have h₁ (s : I) : 𝟙 x ≫ π s ≅ (f ≫ g) ≫ π s :=
    λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso (π s) (u s).some ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (n s).some (e' s) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso f (hg s).some.symm ≪≫
        (α_ _ _ _).symm
  have h₂ : ∀ t, Nonempty ((g ≫ f) ≫ ρ t ≅ 𝟙 y ≫ ρ t) := σ.surjective.forall.2 fun s =>
    ⟨α_ _ _ _ ≪≫ whiskerLeftIso g (n s).some.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (hg s).some (e s) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (c s).some ≪≫ ρ_ _ ≪≫
        (λ_ _).symm⟩
  exact ⟨g, ⟨(hπ.exists_iso h₁).choose⟩, ⟨(hρ.exists_iso fun t => (h₂ t).some).choose⟩⟩

end AreProjections

/-- Restrict a product cone to the lifting properties used for descent. -/
theorem areProjections_of_productCone (S : ProductCone L x) : AreProjections S.π where
  ext := S.hom_ext
  exists_iso γ := ⟨S.isoMk γ, S.isoMk_hom_π γ⟩
  exists_lift f := ⟨S.lift f, fun i => ⟨S.liftπ f i⟩⟩

variable [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B]

/-- A locally additive 2-category with products of finite families has direct sums. -/
theorem hasFiniteSums_of_projections
    (h : ∀ (I : Type v₁) [Finite I] (L : I → B), ∃ (x : B) (π : ∀ s, x ⟶ L s), AreProjections π) :
    HasFiniteSums B := by
  intro n D
  obtain ⟨P, π, hπ⟩ := h (ULift (Fin n)) (fun i => D i.down)
  refine ⟨P, ⟨DirectSum.ofProjections (fun i => π ⟨i⟩) ?_ ?_⟩⟩
  · intro Z f
    obtain ⟨g, e⟩ := hπ.exists_lift (a := Z) fun i => f i.down
    exact ⟨g, fun i => e ⟨i⟩⟩
  · intro a b e
    exact ⟨(hπ.exists_iso (f := a) (g := b) fun i => e i.down).choose⟩

end

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- Finite families of objects have products that are preserved by strict linear 2-functors. -/
theorem exists_areProjections (h : HasFiniteSums B.Obj) {I : Type*} [Finite I] (L : I → B) :
    ∃ (x : B) (π : ∀ s, x ⟶ L s), AreProjections π ∧ ∀ {C : LinearTwoCat.{w, u} k} {F : B → C}
      (Φ : LinearTwoFun B C F) [IsLocallyAdditive C.Obj],
        AreProjections fun s => (Φ.map _ _).obj (π s) := by
  obtain ⟨P, ⟨S⟩⟩ := h.exists_directSum L
  let := Fintype.ofFinite I
  refine ⟨P, S.π, areProjections_of_productCone S.toProductCone, fun {C F} Φ _ => ?_⟩
  exact areProjections_of_productCone
    (S.map Φ.toPseudofunctor fun a b => (Φ.linear a b).1).toProductCone

end CatLib.HigherCategory
