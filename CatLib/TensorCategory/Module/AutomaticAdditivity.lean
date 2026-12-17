/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:10:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Automatic additivity of module functors

For an additive action in the acting variable, the two copies of `m` in
`(𝟙 ⊞ 𝟙) · m` are preserved by every strong module functor. This one
biproduct suffices to recover the addition of arbitrary arrows `m ⟶ n`.
No exactness, rigidity, or scalar-linearity assumption on the functor is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [Preadditive C] [Preadditive M] [Preadditive N]

/-- To prove `F(f + g) = F(f) + F(g)`, it suffices to have two jointly
independent inclusions of the domain and to preserve their sum. -/
theorem map_add_of_inclusions (F : M ⥤ N) {X Y P : M}
    (i j : X ⟶ P) (r s : P ⟶ X) (ir : i ≫ r = 𝟙 X) (iz : i ≫ s = 0)
    (jr : j ≫ r = 0) (js : j ≫ s = 𝟙 X) (h : F.map (i + j) = F.map i + F.map j)
    (f g : X ⟶ Y) : F.map (f + g) = F.map f + F.map g := by
  let c := r ≫ f + s ≫ g
  have l : i ≫ c = f := by simp [c, Preadditive.comp_add, ← Category.assoc, ir, iz]
  have w : j ≫ c = g := by simp [c, Preadditive.comp_add, ← Category.assoc, jr, js]
  rw [← l, ← w, ← Preadditive.add_comp, F.map_comp, h, Preadditive.add_comp, F.map_comp, F.map_comp]

/-- Testing additivity on the copies of a single object under a collection
of additive functors suffices if each object is covered up to isomorphism. -/
theorem additive_of_composites {I : Type*} (F : M ⥤ N) (A : C) [HasBinaryBiproduct A A]
    (G : I → C ⥤ M) [∀ i, (G i).Additive] [∀ i, (G i ⋙ F).Additive]
    (covers : ∀ X : M, ∃ i, Nonempty ((G i).obj A ≅ X)) : F.Additive where
  map_add {X Y f g} := by
    obtain ⟨i, ⟨e⟩⟩ := covers X
    apply (cancel_epi (F.map e.hom)).mp
    rw [Preadditive.comp_add, ← F.map_comp, ← F.map_comp, ← F.map_comp, Preadditive.comp_add]
    let a : A ⟶ A ⊞ A := biprod.inl
    let b : A ⟶ A ⊞ A := biprod.inr
    refine map_add_of_inclusions F ((G i).map a) ((G i).map b)
      ((G i).map biprod.fst) ((G i).map biprod.snd) ?_ ?_ ?_ ?_ ?_ _ _
    · simp [a, ← (G i).map_comp]
    · simp [a, ← (G i).map_comp]
    · simp [b, ← (G i).map_comp]
    · simp [b, ← (G i).map_comp]
    · rw [← (G i).map_add]
      exact (G i ⋙ F).map_add

variable [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [HasBinaryBiproduct (𝟙_ C) (𝟙_ C)] [∀ m : M, (actionRight C m).Additive]
    [∀ n : N, (actionRight C n).Additive]

/-- Every strong module functor between actions additive in the acting
variable is additive. The only biproduct needed in `C` is `𝟙 ⊞ 𝟙`. -/
theorem ModuleFunctor.additiveOfAction (F : ModuleFunctor C M N) : F.toFunctor.Additive := by
  let (m : M) : (actionRight C m ⋙ F.toFunctor).Additive :=
    Functor.additive_of_iso (F := actionRight C (F.toFunctor.obj m))
      (NatIso.ofComponents (fun X => μₗIso F.toFunctor X m)
        (fun f => μₗ_naturality_left F.toFunctor f m))
  exact additive_of_composites F.toFunctor (𝟙_ C) (actionRight C) fun m => ⟨m, ⟨λₗ[C] m⟩⟩

end CatLib
