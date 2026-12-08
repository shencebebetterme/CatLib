module

public import CatLib.FusionCategory.Grothendieck.FusionDuality

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Natural transformations on a split semisimple category -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

section Semisimple

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultifusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- One may choose the summands of a semisimple decomposition among the fixed representatives. -/
theorem exists_rep_decomposition (X : C) :
    ∃ (n : ℕ) (v : Fin n → SimpleClass C), Nonempty (X ≅ ⨁ fun j => (v j).rep) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (j : Fin n) : Simple (V j) := hV j
  exact ⟨n, fun j => SimpleClass.of (V j),
    ⟨e ≪≫ biproduct.mapIso (fun j => (SimpleClass.repOfIso (V j)).symm)⟩⟩

include k in
/-- Morphisms out of X are determined by precomposition with maps from simple representatives. -/
theorem hom_ext_from_simple {X Y : C} {f g : X ⟶ Y}
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ X), a ≫ f = a ≫ g) : f = g := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k X
  apply (cancel_epi e.inv).mp
  apply biproduct.hom_ext'
  intro j
  simpa using h (v j) (biproduct.ι (fun j => (v j).rep) j ≫ e.inv)

include k
variable [IsAlgClosed k] {F : C ⥤ C} [F.Additive] [F.Linear k]
variable (s : ∀ i : SimpleClass C, i.rep ≅ F.obj i.rep)

private theorem simpleComponent_natural (i j : SimpleClass C) (a : i.rep ⟶ j.rep) :
    a ≫ (s j).hom = (s i).hom ≫ F.map a := by
  by_cases h : a = 0
  · simp [h]
  have : IsIso a := (isIso_iff_nonzero a).2 h
  have hij : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso a⟩
  subst j
  obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k a
  simp

/-- Extend a family on simple representatives to one object, testing its compatibility
against arbitrary maps out of each representative. -/
theorem exists_simple_extension_component (X : C) :
    ∃ p : X ≅ F.obj X, ∀ (i : SimpleClass C) (a : i.rep ⟶ X),
      a ≫ p.hom = (s i).hom ≫ F.map a := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k X
  let V (j : Fin n) := (v j).rep
  let t : F.obj X ≅ ⨁ (F.obj ∘ V) := F.mapIso e ≪≫ F.mapBiproduct V
  let b : (⨁ V) ≅ ⨁ (F.obj ∘ V) := biproduct.mapIso fun j => s (v j)
  refine ⟨e ≪≫ b ≪≫ t.symm, fun i a => ?_⟩
  apply (cancel_mono t.hom).mp
  apply biproduct.hom_ext
  intro j
  have hp : t.hom ≫ biproduct.π _ j = F.map (e.hom ≫ biproduct.π V j) := by
    change (F.map e.hom ≫ (F.mapBiproduct V).hom) ≫ _ = _
    rw [Category.assoc, CategoryTheory.Functor.mapBiproduct_hom, F.map_comp]
    exact F.map e.hom ≫= biproduct.lift_π (f := F.obj ∘ V) (fun j => F.map (biproduct.π V j)) j
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  change a ≫ e.hom ≫ (biproduct.map (fun j => (s (v j)).hom)) ≫ biproduct.π _ j = _
  rw [biproduct.map_π, hp, ← F.map_comp]
  simpa only [Category.assoc] using simpleComponent_natural k s i (v j) (a ≫ e.hom ≫ biproduct.π V j)

/-- A family of isomorphisms on the simple representatives extends to a natural isomorphism. -/
theorem exists_natIso_extending_simples :
    ∃ p : 𝟭 C ≅ F, ∀ i, p.hom.app i.rep = (s i).hom := by
  choose p hp using exists_simple_extension_component k s
  have natural {X Y : C} (a : X ⟶ Y) : a ≫ (p Y).hom = (p X).hom ≫ F.map a := by
    apply hom_ext_from_simple k
    intro i u
    rw [← Category.assoc, hp, ← Category.assoc, hp, Category.assoc, F.map_comp]
  refine ⟨NatIso.ofComponents p (fun a => natural a), fun i => ?_⟩
  simpa using hp i.rep i (𝟙 _)

end Semisimple

end CatLib.FusionCenter
