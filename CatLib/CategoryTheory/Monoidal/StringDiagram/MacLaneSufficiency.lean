/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:23:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.MacLaneTransport

/-! # Mac Lane coherence from the original equations

The ground-free cases adjoin a fresh isolated object. For the unital
case we use the prescribed ground object, left constraint and commutor.
The two redundant unit equations of §5 need not be assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.MacLane
open CategoryTheory MonoidalCategory BraidedCategory StringDiagram Boundary TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D I : Type*} [Category* C] [Category* D] {A : TensorReassociation C}

/-- A faithful tensor comparison into a symmetric monoidal category reflects
coherence if it respects the allowed commutors and left identities. -/
theorem symmetric_reflect [MonoidalCategory D] [SymmetricCategory D]
    {R : A.Calculus} (c : I → C) {F : C ⥤ D} [F.Faithful]
    (p : A.Comparison (ofMonoidal D) F) (u : ∀ K, R.ground K → (𝟙_ D ≅ F.obj K))
    (sw : ∀ (s : A.Commutor), R.commutes s → ∀ X Y,
      (p.μ X Y).hom ≫ F.map (s.β X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ (p.μ Y X).hom)
    (un : ∀ K hk X, (u K hk).hom ▷ F.obj X ≫ (p.μ K X).hom ≫ F.map ((R.identity K hk).hom.app X) =
      (λ_ (F.obj X)).hom) : CoherentAt R c := by
  refine reflect p u (symmetric (F.obj ∘ c)) ?_ ?_
  · intro s hs X Y x y
    refine ⟨_, ⟨StructuralPath.swap x.shape y.shape, rfl⟩, ?_⟩
    simp only [StructuralPath.iso, comparison, Iso.trans_hom, tensorIso_hom, Category.assoc,
      sw s hs, braiding_naturality_assoc]
  · intro K hk X x
    refine ⟨_, ⟨StructuralPath.left x.shape, rfl⟩, ?_⟩
    simp only [StructuralPath.iso, comparison, Iso.trans_hom, tensorIso_hom,
      tensorHom_def', Category.assoc]
    erw [un K hk X]
    exact (leftUnitor_naturality _).symm

variable (i : ∀ X Y Z, IsIso (A.α X Y Z)) (pent : ∀ Z, A.PentagonAt Z)
  (s : A.Commutor) (hs : s.Involutive) (hh : s.Hexagon) {K : C}
  (L : A.tensorLeft K ≅ 𝟭 C) (ht : s.Triangle L) (c : I → C)

include pent in
/-- Mac Lane 3.1 for an arbitrary multiplication, without assuming a unit. -/
theorem associative_coherence : CoherentAt (associative i) c := by
  have : A.Coherent := ⟨i, pent⟩
  let := FormalUnit.monoidal A
  have := (FormalUnit.fullyFaithful C).faithful
  intro a b x y f g n hf hg
  exact reflect (R := associative i) (c := c) (F := FormalUnit.inclusion C) (FormalUnit.inclusionComparison A)
    (fun _ h => False.elim h) (rebracket _) (fun _ h => False.elim h) (fun _ h => False.elim h) n hf hg

include pent hs hh in
/-- Mac Lane 4.2 for a natural involutive commutor and one hexagon. -/
theorem commutative_coherence : CoherentAt (commutative i s) c := by
  have : A.Coherent := ⟨i, pent⟩
  let := FormalUnit.monoidal A
  let := (s.extend i).symmetric (FormalUnit.constraints A i)
    (s.extend_involutive i hs) (s.extend_hexagon i hh)
  have := (FormalUnit.fullyFaithful C).faithful
  intro a b x y f g n hf hg
  refine symmetric_reflect (R := commutative i s) c (F := FormalUnit.inclusion C) (FormalUnit.inclusionComparison A)
    (fun _ h => False.elim h) ?_ (fun _ h => False.elim h) n hf hg
  intro t h X Y
  change t = s at h
  subst t
  exact (Category.id_comp _).trans (Category.comp_id _).symm

include pent hs hh ht in
/-- Mac Lane 5.1 with the given identity object. The second diagram of
(5.3) suffices in addition to the symmetric semimonoidal equations. -/
theorem unital_coherence : CoherentAt (unital i s L) c := by
  have : A.Coherent := ⟨i, pent⟩
  let := (s.lr L ht).monoidal
  let := s.symmetric (s.lr L ht) hs hh
  let p : A.Comparison (ofMonoidal C) (𝟭 C) := {
    μ _ _ := Iso.refl _
    natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
    assoc X Y Z := by
      simp only [Iso.refl_hom, Functor.id_obj, Functor.id_map, TensorReassociation.left,
        TensorReassociation.right, TensorReassociation.map_id, Category.id_comp, Category.comp_id]
      rfl }
  let u (X : C) (h : (unital i s L).ground X) : 𝟙_ C ≅ (𝟭 C).obj X :=
    eqToIso (show X = K from h).symm
  intro a b x y f g n hf hg
  refine symmetric_reflect (R := unital i s L) c p u ?_ ?_ n hf hg
  · intro t h X Y
    change t = s at h
    subst t
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro X h Y
    change X = K at h
    subst X
    change (𝟙 K) ▷ Y ≫ 𝟙 _ ≫ L.hom.app Y = L.hom.app Y
    rw [id_whiskerRight, Category.id_comp, Category.id_comp]

end CatLib.MacLane
