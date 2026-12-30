/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Completeness
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
/-!
# Natural transformations between additive functors on decomposed objects

Let `C` be a preadditive category and `X : I → C` a family. A finite
expression for each identity as a sum of maps factoring through the
family suffices to extend compatible components to a natural transformation
of additive functors. This covers both actual decompositions and retracts
of finite sums, even when the ambient category lacks biproducts.

This is the one-variable companion of
`CatLib.CategoryTheory.Semisimple.BiadditiveExtension`.

* `Decomposition.hom_ext_of_map_ι`: a morphism out of `P Z` is determined by its composites
  with the images of the inclusions of the summands of `Z`.
* `natTrans_ext_of_additive`: a natural transformation `P ⟶ Q` is determined by its
  components at the members of the family.
* `exists_natTrans_of_additive`: a family of morphisms `P (X i) ⟶ Q (X i)` that is natural
  with respect to the morphisms between members of the family is the restriction of a natural
  transformation `P ⟶ Q`.
* `exists_natIso_of_additive`: the same for families of isomorphisms and natural
  isomorphisms.
-/

namespace CategoryTheory.Semisimple

open Limits

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E]
  {I : Type w} {X : I → C}

/-
The factorization argument is adapted from
CatLib.CategoryTheory.Semisimple.SimpleTransformations.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/

/-- The identity factors additively through a finite list of members of `X`.
When the corresponding biproduct exists this means that `Z` is a retract of it. -/
def IsRetractOfFiniteSum (X : I → C) (Z : C) : Prop :=
  ∃ (n : ℕ) (v : Fin n → I) (ι : ∀ j, X (v j) ⟶ Z) (π : ∀ j, Z ⟶ X (v j)),
    ∑ j, π j ≫ ι j = 𝟙 Z

theorem Decomposition.isRetractOfFiniteSum {Z : C} (D : Decomposition X Z) :
    IsRetractOfFiniteSum X Z :=
  ⟨D.n, D.idx, D.ι, D.π, D.total⟩

namespace IsRetractOfFiniteSum

/-- A direct sum presentation gives an additive factorization of the identity. -/
theorem of_iso {n : ℕ} (v : Fin n → I) [HasBiproduct (X ∘ v)] {Z : C}
    (e : Z ≅ ⨁ (X ∘ v)) : IsRetractOfFiniteSum X Z := by
  let V := X ∘ v
  refine ⟨n, v, fun j => biproduct.ι V j ≫ e.inv, fun j => e.hom ≫ biproduct.π V j, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
  rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]

variable (F G : C ⥤ E) [F.Additive] [G.Additive]

/-- Testing on the specified generating maps suffices after any additive functor. -/
theorem hom_ext_of_total {Z : C} {W : E} {f g : F.obj Z ⟶ W}
    {J : Type*} [Fintype J] {V : J → C} (ι : ∀ j, V j ⟶ Z) (π : ∀ j, Z ⟶ V j)
    (total : ∑ j, π j ≫ ι j = 𝟙 Z) (h : ∀ j, F.map (ι j) ≫ f = F.map (ι j) ≫ g) : f = g := by
  have e := congrArg F.map total
  rw [F.map_sum, F.map_id] at e
  rw [← Category.id_comp f, ← Category.id_comp g, ← e, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [F.map_comp, Category.assoc, Category.assoc, h]

/-- A map out of an additive image is determined by precomposition with the family. -/
theorem map_ext {Z : C} {W : E} {f g : F.obj Z ⟶ W} (d : IsRetractOfFiniteSum X Z)
    (h : ∀ i (a : X i ⟶ Z), F.map a ≫ f = F.map a ≫ g) : f = g := by
  obtain ⟨_, v, ι, π, total⟩ := d
  exact hom_ext_of_total F (V := X ∘ v) ι π total (fun j => h (v j) (ι j))

variable (d : ∀ Z, IsRetractOfFiniteSum X Z)

include d in
/-- Agreement on generators implies agreement everywhere. -/
theorem natTrans_ext {P Q : C ⥤ E} [P.Additive] {a b : P ⟶ Q}
    (h : ∀ i, a.app (X i) = b.app (X i)) : a = b := by
  ext Z
  apply map_ext P (d Z)
  intro i f
  rw [a.naturality, b.naturality, h]

variable (t : ∀ i, F.obj (X i) ⟶ G.obj (X i))
    (ht : ∀ i j (f : X i ⟶ X j), F.map f ≫ t j = t i ≫ G.map f)

include ht in
omit [F.Additive] in
/-- Compatible components extend to a given retract using only additivity of the target. -/
theorem exists_component {Z : C} (h : IsRetractOfFiniteSum X Z) :
    ∃ u : F.obj Z ⟶ G.obj Z, ∀ i (a : X i ⟶ Z), F.map a ≫ u = t i ≫ G.map a := by
  obtain ⟨_, v, i, p, total⟩ := h
  refine ⟨∑ j, F.map (p j) ≫ t (v j) ≫ G.map (i j), fun l a => ?_⟩
  have e := congrArg G.map total
  rw [G.map_sum, G.map_id] at e
  rw [← Category.comp_id (G.map a), ← e, Preadditive.comp_sum, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Category.assoc, ← F.map_comp, ← Category.assoc, ht, Category.assoc,
      G.map_comp, G.map_comp, Category.assoc]

/-- Extend compatible components to an additive natural transformation. -/
noncomputable def extend : F ⟶ G where
  app Z := (exists_component F G t ht (d Z)).choose
  naturality Z W f := by
    apply map_ext F (d Z)
    intro i a
    have hz := (exists_component F G t ht (d Z)).choose_spec i a
    have hw := (exists_component F G t ht (d W)).choose_spec i (a ≫ f)
    rw [← Category.assoc, ← F.map_comp, hw, G.map_comp, ← Category.assoc, ← hz, Category.assoc]

/-- The extension has the prescribed value on every member of the family. -/
theorem extend_app (i : I) : (extend F G d t ht).app (X i) = t i := by
  have h := (exists_component F G t ht (d (X i))).choose_spec i (𝟙 _)
  rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
  exact h

variable (v : ∀ i, F.obj (X i) ≅ G.obj (X i))
    (hv : ∀ i j (f : X i ⟶ X j), F.map f ≫ (v j).hom = (v i).hom ≫ G.map f)

/-- Compatible isomorphisms on a generating family extend to an isomorphism of functors. -/
noncomputable def extendIso : F ≅ G where
  hom := extend F G d (fun i => (v i).hom) hv
  inv := extend G F d (fun i => (v i).inv) fun i j f => by
    apply (cancel_epi (v i).hom).mp
    rw [← Category.assoc, ← hv i j f, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  hom_inv_id := by
    apply natTrans_ext d
    intro i
    rw [NatTrans.comp_app, extend_app, extend_app, Iso.hom_inv_id, NatTrans.id_app]
  inv_hom_id := by
    apply natTrans_ext d
    intro i
    rw [NatTrans.comp_app, extend_app, extend_app, Iso.inv_hom_id, NatTrans.id_app]

theorem extendIso_hom_app (i : I) : (extendIso F G d v hv).hom.app (X i) = (v i).hom :=
  extend_app F G d (fun j => (v j).hom) hv i

end IsRetractOfFiniteSum

namespace Decomposition

/-- The identity of the value of an additive functor at a decomposed object is the sum of the
images of the projections to the summands followed by the images of the inclusions. -/
theorem sum_map_π_comp_map_ι (P : C ⥤ E) [P.Additive] {Z : C} (D : Decomposition X Z) :
    ∑ j, P.map (D.π j) ≫ P.map (D.ι j) = 𝟙 (P.obj Z) := by
  rw [← P.map_id, ← D.total, P.map_sum]
  exact Finset.sum_congr rfl fun j _ => (P.map_comp _ _).symm

/-- A morphism out of the value of an additive functor at a decomposed object is determined by
its composites with the images of the inclusions of the summands. -/
theorem hom_ext_of_map_ι {P : C ⥤ E} [P.Additive] {Z : C} (D : Decomposition X Z) {W : E}
    {φ ψ : P.obj Z ⟶ W} (h : ∀ j, P.map (D.ι j) ≫ φ = P.map (D.ι j) ≫ ψ) : φ = ψ :=
  IsRetractOfFiniteSum.hom_ext_of_total P (V := X ∘ D.idx) D.ι D.π D.total h

end Decomposition

variable {P Q : C ⥤ E}

/-- Two natural transformations out of an additive functor are equal as soon as they have the
same components at the members of a family of which every object is a finite direct sum. -/
theorem natTrans_ext_of_additive (hX : ∀ Z : C, Nonempty (Decomposition X Z)) [P.Additive]
    {τ τ' : P ⟶ Q} (h : ∀ i, τ.app (X i) = τ'.app (X i)) : τ = τ' :=
  IsRetractOfFiniteSum.natTrans_ext (fun Z => (hX Z).some.isRetractOfFiniteSum) h

/-- **Extension of natural families.** Let every object of `C` be a finite direct sum of
members of the family `X`, and let `P` and `Q` be additive functors on `C`. A family of
morphisms `t i : P (X i) ⟶ Q (X i)` that is natural with respect to the morphisms between
members of the family consists of the components of a natural transformation `P ⟶ Q`. -/
theorem exists_natTrans_of_additive (hX : ∀ Z : C, Nonempty (Decomposition X Z))
    (P Q : C ⥤ E) [P.Additive] [Q.Additive] (t : ∀ i, P.obj (X i) ⟶ Q.obj (X i))
    (ht : ∀ {i i' : I} (u : X i ⟶ X i'), P.map u ≫ t i' = t i ≫ Q.map u) :
    ∃ τ : P ⟶ Q, ∀ i, τ.app (X i) = t i := by
  let d := fun Z => (hX Z).some.isRetractOfFiniteSum
  exact ⟨IsRetractOfFiniteSum.extend P Q d t (fun _ _ => ht),
    IsRetractOfFiniteSum.extend_app P Q d t (fun _ _ => ht)⟩

/-- **Extension of natural families of isomorphisms.** Let every object of `C` be a finite
direct sum of members of the family `X`, and let `P` and `Q` be additive functors on `C`. A
family of isomorphisms `t i : P (X i) ≅ Q (X i)` that is natural with respect to the
morphisms between members of the family consists of the components of a natural isomorphism
`P ≅ Q`. -/
theorem exists_natIso_of_additive (hX : ∀ Z : C, Nonempty (Decomposition X Z))
    (P Q : C ⥤ E) [P.Additive] [Q.Additive] (t : ∀ i, P.obj (X i) ≅ Q.obj (X i))
    (ht : ∀ {i i' : I} (u : X i ⟶ X i'), P.map u ≫ (t i').hom = (t i).hom ≫ Q.map u) :
    ∃ τ : P ≅ Q, ∀ i, τ.hom.app (X i) = (t i).hom := by
  let d := fun Z => (hX Z).some.isRetractOfFiniteSum
  exact ⟨IsRetractOfFiniteSum.extendIso P Q d t (fun _ _ => ht),
    IsRetractOfFiniteSum.extendIso_hom_app P Q d t (fun _ _ => ht)⟩

end CategoryTheory.Semisimple
