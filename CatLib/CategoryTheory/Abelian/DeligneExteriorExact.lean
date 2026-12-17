/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:20:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom

/-! # Exactness of the exterior product (EGNO 1.11.2(iv))

Restricted Yoneda detects equality by testing on all exterior products.
The Hom formula then reduces preservation of monomorphisms to injectivity
of tensor products of injective linear maps over a field.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe v l
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => T.tensor.obj

/-- Exterior products jointly separate morphisms, even without enough projectives. -/
theorem exterior_hom_ext {X Y : E} (f g : X ⟶ Y)
    (h : ∀ (P : C) (Q : D) (a : (J).obj (P,Q) ⟶ X), a ≫ f = a ≫ g) : f = g := by
  apply (T.exteriorYonedaEquiv X Y).injective
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun a => h W.unop.1 W.unop.2 a

/-- EGNO 1.11.2(iv). The exterior product of two monomorphisms is monic. -/
theorem mono_exterior_map {X Y : C} {A B : D} (f : X ⟶ Y) (g : A ⟶ B) [Mono f] [Mono g] :
    Mono ((J).map (f ×ₘ g)) := by
  constructor
  intro Z a b eq
  apply T.exterior_hom_ext
  intro P Q z
  obtain ⟨x, hx⟩ := (T.exteriorHomEquiv P X Q A).surjective (z ≫ a)
  obtain ⟨y, hy⟩ := (T.exteriorHomEquiv P X Q A).surjective (z ≫ b)
  have comp (v : (P ⟶ X) ⊗[k] (Q ⟶ A)) :
      T.exteriorHomEquiv P Y Q B (TensorProduct.map
        (Linear.rightComp k P f) (Linear.rightComp k Q g) v) =
        T.exteriorHomEquiv P X Q A v ≫ (J).map (f ×ₘ g) := by
    induction v with
    | tmul p q => simp [← Functor.map_comp]
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, Preadditive.add_comp]
  rw [← hx, ← hy]
  apply congrArg
  apply TensorProduct.map_injective_of_flat_flat (Linear.rightComp k P f) (Linear.rightComp k Q g)
    (fun _ _ h => (cancel_mono f).mp h) (fun _ _ h => (cancel_mono g).mp h)
  apply (T.exteriorHomEquiv P Y Q B).injective
  rw [comp, comp, hx, hy, Category.assoc, eq, Category.assoc]

/-- Exactness of both slices of the exterior product. -/
theorem exterior_biexact :
    (∀ Y : D, PreservesFiniteLimits (Prod.sectL C Y ⋙ J)) ∧
    (∀ X : C, PreservesFiniteLimits (Prod.sectR X D ⋙ J)) := by
  constructor
  · intro Y
    let F := Prod.sectL C Y ⋙ J
    let : F.Additive := T.tensor.additiveLeft Y
    have h := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp
      (T.tensor.property.1 Y).1
    apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
    intro S hs
    have := hs.mono_f
    exact ⟨(h S hs).1, T.mono_exterior_map S.f (𝟙 Y)⟩
  · intro X
    let F := Prod.sectR X D ⋙ J
    let : F.Additive := T.tensor.additiveRight X
    have h := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp
      (T.tensor.property.2 X).1
    apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
    intro S hs
    have := hs.mono_f
    exact ⟨(h S hs).1, T.mono_exterior_map (𝟙 X) S.f⟩

end CatLib.DeligneTensorProduct
