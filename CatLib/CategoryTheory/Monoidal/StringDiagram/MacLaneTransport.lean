/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:21:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.MacLanePaths

/-! # Reflecting coherence along a faithful functor

The target category may have more structural maps than the source.
We need only a comparison for tensor products, the specified constants,
and those commutors and identity maps allowed by the source calculus.
-/

@[expose] public section
noncomputable section
namespace CatLib.MacLane
open CategoryTheory MonoidalCategory StringDiagram Boundary TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D I : Type*} [Category* C] [Category* D] [MonoidalCategory D]

/-- A collection of structural paths in a target with coherence on
multilinear expressions. -/
structure Paths (d : I → D) where
  rel : ∀ (a b : Boundary I), (a.obj d ≅ b.obj d) → Prop
  refl (a) : rel a a (Iso.refl _)
  assoc (x y z) : rel ((x ⋆ᵇ y) ⋆ᵇ z) (x ⋆ᵇ y ⋆ᵇ z) (α_ (x.obj d) (y.obj d) (z.obj d))
  symm {a b f} : rel a b f → rel b a f.symm
  trans {a b x f g} : rel a b f → rel b x g → rel a x (f ≪≫ g)
  pair {a b x y f g} : rel a b f → rel x y g → rel (a ⋆ᵇ x) (b ⋆ᵇ y) (f ⊗ᵢ g)
  unique {a b f g} : a.word.Nodup → rel a b f → rel a b g → f.hom = g.hom

/-- Associative paths, with no crossings. -/
def rebracket (d : I → D) : Paths d where
  rel a b f := ∃ p : Move I a b, p.iso d = f
  refl _ := ⟨.refl _, rfl⟩
  assoc _ _ _ := ⟨.assoc _ _ _, rfl⟩
  symm := by rintro _ _ _ ⟨p, rfl⟩; exact ⟨p.symm, rfl⟩
  trans := by rintro _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p.trans q, rfl⟩
  pair := by rintro _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p.pair q, rfl⟩
  unique := by rintro _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact Move.unique d p q

/-- Symmetric structural paths. -/
def symmetric [SymmetricCategory D] (d : I → D) : Paths d where
  rel a b f := ∃ p : StructuralPath I a b, p.iso d = f
  refl _ := ⟨.refl _, rfl⟩
  assoc _ _ _ := ⟨.assoc _ _ _, rfl⟩
  symm := by rintro _ _ _ ⟨p, rfl⟩; exact ⟨p.symm, rfl⟩
  trans := by rintro _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p.trans q, rfl⟩
  pair := by rintro _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p.pair q, rfl⟩
  unique := by
    rintro _ _ _ _ h ⟨p, rfl⟩ ⟨q, rfl⟩
    exact StructuralPath.coherence d p q h

variable {A : TensorReassociation C} {R : A.Calculus} {c : I → C} {F : C ⥤ D}
  (p : A.Comparison (ofMonoidal D) F) (u : ∀ K, R.ground K → (𝟙_ D ≅ F.obj K))

/-- The comparison at a whole expression, using the given unit isomorphisms
only where a ground symbol occurs. -/
def comparison : {X : C} → (x : Term R c X) → x.shape.obj (F.obj ∘ c) ≅ F.obj X
  | _, .var _ => Iso.refl _
  | _, .ground K h => u K h
  | _, .pair x y => (comparison x ⊗ᵢ comparison y) ≪≫ p.μ _ _

variable (P : Paths (F.obj ∘ c)) {X Y : C} {x : Term R c X} {y : Term R c Y}

/-- The structural square expressing a given arrow by a path in the target. -/
def Represented (x : Term R c X) (y : Term R c Y) (f : X ≅ Y) : Prop :=
  ∃ t, P.rel x.shape y.shape t ∧
    t.hom ≫ (comparison p u y).hom = (comparison p u x).hom ≫ F.map f.hom

variable (sw : ∀ (s : A.Commutor), R.commutes s → ∀ {X Y} (x : Term R c X) (y : Term R c Y),
    Represented p u P (x.pair y) (y.pair x) (s.β X Y))
  (un : ∀ (K : C) (hk : R.ground K), ∀ {X} (x : Term R c X),
    Represented p u P ((Term.ground K hk).pair x) x ((R.identity K hk).app X))

include sw un

/-- Transport of a generated arrow, by induction on its construction. -/
theorem represented_of_generated {f : X ≅ Y} (hf : Generated R c x y f) :
    Represented p u P x y f := by
  induction hf with
  | refl x => exact ⟨_, P.refl _, by simp⟩
  | swap s h x y => exact sw s h x y
  | left K h x => exact un K h x
  | @assoc X Y Z x y z =>
    refine ⟨_, P.assoc _ _ _, ?_⟩
    have ha : (p.μ X Y).hom ▷ F.obj Z ≫ (p.μ (A.tensor X Y) Z).hom ≫ F.map (A.α X Y Z) =
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (p.μ Y Z).hom ≫
        (p.μ X (A.tensor Y Z)).hom := by
      simpa only [TensorReassociation.left, TensorReassociation.right, ofMonoidal,
        tensorHom_id, id_tensorHom] using p.assoc X Y Z
    simp only [comparison, Iso.trans_hom, tensorIso_hom, asIso_hom, Category.assoc,
      ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc, ha,
      associator_naturality_assoc]
  | symm h ih =>
    obtain ⟨t, ht, w⟩ := ih
    refine ⟨_, P.symm ht, ?_⟩
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, w,
      Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  | trans h k ih jh =>
    obtain ⟨t, ht, w⟩ := ih
    obtain ⟨v, hv, z⟩ := jh
    refine ⟨_, P.trans ht hv, ?_⟩
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, z, ← Category.assoc, w, F.map_comp,
      Category.assoc]
  | @pair _ _ _ _ x y z w f g h k ih jh =>
    obtain ⟨t, ht, l⟩ := ih
    obtain ⟨v, hv, r⟩ := jh
    refine ⟨_, P.pair ht hv, ?_⟩
    have hn : (F.map f.hom ⊗ₘ F.map g.hom) ≫ (p.μ _ _).hom =
        (p.μ _ _).hom ≫ F.map (A.map f.hom g.hom) := p.natural _ _
    simp only [comparison, mapIso, Iso.trans_hom, tensorIso_hom, Category.assoc,
      ← hn, tensorHom_comp_tensorHom_assoc, l, r]

/-- Reflect coherence from a larger category. No faithfulness is needed
of the operation of tensoring by an object. -/
theorem reflect [F.Faithful] : CoherentAt R c := by
  intro X Y x y f g n hf hg
  obtain ⟨t, ht, a⟩ := represented_of_generated p u P sw un hf
  obtain ⟨v, hv, b⟩ := represented_of_generated p u P sw un hg
  apply F.map_injective
  apply (cancel_epi (comparison p u x).hom).mp
  rw [← a, ← b, P.unique n ht hv]

end CatLib.MacLane
