/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:43:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.Orbit.Extension
public import CatLib.TensorCategory.Module.InvertibleAction
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Module transformations tested on the stabilizer of a simple -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [Abelian C] [Abelian M] [Abelian N] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] {I : Type*} (L : I → C)
    {m : M} [(actionRight C m).Additive]

/-- Finite direct sums of translates cover every object. -/
theorem dense_of_orbit (ss : ∀ n : M, IsFiniteSemisimple n)
    (reach : ∀ i : SimpleClass M, ∃ a, Nonempty (L a ⊙ₗ m ≅ i.rep)) :
    ∀ n : M, ∃ X : C, Nonempty (Retract n (X ⊙ₗ m)) := by
  intro n
  obtain ⟨r,v,⟨e⟩⟩ := (ss n).exists_rep_decomposition
  choose a h using fun j => reach (v j)
  let u : n ≅ (actionRight C m).obj (⨁ fun j => L (a j)) :=
    e ≪≫ biproduct.mapIso (fun j => (h j).some.symm) ≪≫
      ((actionRight C m).mapBiproduct (fun j => L (a j))).symm
  exact ⟨_,⟨⟨u.hom,u.inv,u.hom_inv_id⟩⟩⟩

variable {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] [F.Additive] [G.Additive]

theorem returns_iff_stabilizer [Simple m] (ss : ∀ X : C, IsFiniteSemisimple X)
    (lines : ∀ i : SimpleClass C, ∃ a, Nonempty (L a ≅ i.rep))
    (inv : ∀ a, IsTensorInvertible (L a)) (t : F.obj m ⟶ G.obj m) :
    Returns C t ↔ ∀ (a : I) (e : L a ⊙ₗ m ≅ m), Square e.hom (translated (L a) t) t := by
  refine ⟨fun h a e => h _ _,fun h X f => ?_⟩
  unfold Square
  apply Semisimple.map_ext_simple (actionRight C m ⋙ F) (ss X)
  intro i g
  obtain ⟨a,⟨u⟩⟩ := lines i
  have au := (inv a).isEquivalence_actionLeft M
  have : Simple (L a ⊙ₗ m) := simple_obj (actionLeft M (L a)) m
  have check (r : L a ⊙ₗ m ⟶ m) : Square r (translated (L a) t) t := by
    by_cases z : r = 0
    · simp [Square,z]
    let := isIso_of_hom_simple z
    exact h a (asIso r)
  apply (cancel_epi ((actionRight C m ⋙ F).map u.hom)).mp
  rw [← Category.assoc _ _ (F.map f ≫ t),← Category.assoc _ _ (translated X t ≫ _),
    ← Functor.map_comp]
  let p := (u.hom ≫ g) ⊵ₗ m
  have q := check (p ≫ f)
  have w := Square.left (u.hom ≫ g) t
  unfold Square at q w
  rw [map_comp,map_comp,Category.assoc] at q
  change F.map p ≫ _ = F.map p ≫ _
  rw [q,← Category.assoc (F.map p),w,Category.assoc]

end CatLib.ModuleFunctor
