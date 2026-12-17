/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:40:19 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.DualIso

/-! # Determination of a tensor functor by the positive strand

Transport an isomorphism of the two images of the generator to the
negative strand by duality. Extend it recursively to words, then check
naturality by induction on tangle expressions.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

universe v
variable {k : Type v} [CommRing k] {t : k} {σ : Option k} {D : Type*} [Category* D] [MonoidalCategory D]
  [BraidedCategory D] [Preadditive D] [Linear k D]
  (F G : Word t σ ⥤ D) [F.Braided] [G.Braided] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

section
variable (i : F.obj (positive t σ) ≅ G.obj (positive t σ)) (j : F.obj (negative t σ) ≅ G.obj (negative t σ))

/-- An isomorphism for each parenthesized word. -/
def component (a : Boundary) : F.obj ⟨a⟩ ≅ G.obj ⟨a⟩ :=
  match a with
  | .up => i
  | .down => j
  | .empty => (εIso F).symm ≪≫ εIso G
  | .tensor a b => (μIso F ⟨a⟩ ⟨b⟩).symm ≪≫
      tensorIso (component a) (component b) ≪≫ μIso G ⟨a⟩ ⟨b⟩

/-- Compatibility on the unit and tensor words. -/
def compareWords : Comparison F G where
  iso a := component F G i j a.boundary
  unit := by
    change ε F ≫ η F ≫ ε G = ε G
    rw [ε_η_assoc]
  tensor := by
    rintro ⟨a⟩ ⟨b⟩
    change μ F ⟨a⟩ ⟨b⟩ ≫ δ F _ _ ≫ _ = _
    rw [μ_δ_assoc]
    rfl

end

variable {F G}
theorem naturalTerm (e : Comparison F G)
    (cup : e.Natural (η_ (positive t σ) (negative t σ)))
    (cap : e.Natural (ε_ (positive t σ) (negative t σ)))
    (form : ∀ h : σ.isSome, e.Natural (formIso t h).hom)
    {a b : Boundary} (f : Term k σ a b) :
    e.Natural (diagram (t := t) (σ := σ) (x := ⟨a⟩) (y := ⟨b⟩) f) := by
  induction f with
  | ident a => change e.Natural (𝟙 ⟨a⟩); simp [Comparison.Natural]
  | comp f g hf hg => exact e.comp hf hg
  | parallel f g hf hg => exact e.parallel hf hg
  | @zero a b => change e.Natural (0 : (⟨a⟩ : Word t σ) ⟶ ⟨b⟩); simp [Comparison.Natural]
  | @add a b f g hf hg =>
    change e.Natural (diagram (t := t) (σ := σ) (x := ⟨a⟩) (y := ⟨b⟩) f + diagram g)
    unfold Comparison.Natural at *
    rw [F.map_add,G.map_add,Preadditive.add_comp,Preadditive.comp_add,hf,hg]
  | @scale a b r f hf =>
    change e.Natural (r • diagram (t := t) (σ := σ) (x := ⟨a⟩) (y := ⟨b⟩) f)
    unfold Comparison.Natural at *
    rw [F.map_smul,G.map_smul,Linear.smul_comp,Linear.comp_smul,hf]
  | assoc a b c => exact e.assoc ⟨a⟩ ⟨b⟩ ⟨c⟩
  | unassoc a b c => exact e.inv _ (e.assoc ⟨a⟩ ⟨b⟩ ⟨c⟩)
  | left a => exact e.left ⟨a⟩
  | unleft a => exact e.inv _ (e.left ⟨a⟩)
  | right a => exact e.right ⟨a⟩
  | unright a => exact e.inv _ (e.right ⟨a⟩)
  | cross a b => exact e.cross ⟨a⟩ ⟨b⟩
  | cup => exact cup
  | cap => exact cap
  | form h => exact form h
  | unform h => exact e.inv _ (form h)

theorem naturality (e : Comparison F G)
    (cup : e.Natural (η_ (positive t σ) (negative t σ)))
    (cap : e.Natural (ε_ (positive t σ) (negative t σ)))
    (form : ∀ h : σ.isSome, e.Natural (formIso t h).hom)
    {a b : Word t σ} (f : a ⟶ b) : e.Natural f := by
  obtain ⟨f⟩ := f
  exact naturalTerm e cup cap form f

/-- A compatible pair of isomorphisms determines an isomorphism on words. -/
theorem iso_of_pair (i : F.obj (positive t σ) ≅ G.obj (positive t σ))
    (j : F.obj (negative t σ) ≅ G.obj (negative t σ))
    (cup : (compareWords F G i j).Natural (η_ (positive t σ) (negative t σ)))
    (cap : (compareWords F G i j).Natural (ε_ (positive t σ) (negative t σ)))
    (form : ∀ h : σ.isSome, (compareWords F G i j).Natural (formIso t h).hom) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ e.hom.app (positive t σ) = i.hom := by
  let α := NatIso.ofComponents (compareWords F G i j).iso
    (fun f => naturality _ cup cap form f)
  exact ⟨α, ⟨(compareWords F G i j).unit,(compareWords F G i j).tensor⟩, rfl⟩

/-- Two linear symmetric tensor functors on oriented words are
monoidally isomorphic as soon as their positive strands are isomorphic. -/
theorem iso_of_positive {F G : Word t none ⥤ D} [F.Braided] [G.Braided]
    [F.Additive] [G.Additive] [F.Linear k] [G.Linear k] (i : F.obj (positive t none) ≅ G.obj (positive t none)) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ e.hom.app (positive t none) = i.hom := by
  let := mapExactPairing F (positive t none) (negative t none)
  let := mapExactPairing G (positive t none) (negative t none)
  obtain ⟨j,hj,hj'⟩ := dualIso (Y := F.obj (negative t none)) (Y' := G.obj (negative t none)) i
  let e := compareWords F G i j
  exact iso_of_pair i j (e.cup _ _ hj) (e.cap _ _ hj') (fun h => by cases h)

end CatLib.OrientedBrauer
