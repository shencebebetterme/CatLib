/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The braided functor from the linear product induced by a bilinear functor of two variables.
-/
public import CatLib.TensorCategory.DeligneProduct
public import CatLib.TensorCategory.ProdBraided

@[expose] public section
/-! # The functor from the linear product induced by a bilinear functor -/

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

section Lift

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}
  (hT : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
    (T.obj (X, Y) ⟶ T.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))

/-- The functor from the `k`-linear product `C ⊗ₖ D` induced by a bilinear functor `T`: it is `T`
on objects and sends a tensor `f ⊗ g` of morphisms to `T (f, g)`. -/
noncomputable def bilinearLift : LinearProduct k C D ⥤ E where
  obj p := T.obj (p.1, p.2)
  map {p q} t := (hT p.1 q.1 p.2 q.2).choose t
  map_id p := ((hT p.1 p.1 p.2 p.2).choose_spec (𝟙 p.1) (𝟙 p.2)).trans (T.map_id _)
  map_comp s t :=
    map_map₂_comp_of_tmul (hT _ _ _ _).choose (hT _ _ _ _).choose_spec (hT _ _ _ _).choose
      (hT _ _ _ _).choose_spec (hT _ _ _ _).choose (hT _ _ _ _).choose_spec s t

/-- The induced functor sends the tensor `f ⊗ g` to `T (f, g)`. -/
theorem bilinearLift_map_homMk {p q : LinearProduct k C D} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (bilinearLift hT).map (LinearProduct.homMk f g) = T.map (Prod.mkHom f g) :=
  (hT p.1 q.1 p.2 q.2).choose_spec f g

instance bilinearLift_additive : (bilinearLift hT).Additive where
  map_add {p q s t} := (hT p.1 q.1 p.2 q.2).choose.map_add s t

instance bilinearLift_linear : (bilinearLift hT).Linear k where
  map_smul {p q} s a := (hT p.1 q.1 p.2 q.2).choose.map_smul a s

end Lift

end CatLib.TensorCategory
