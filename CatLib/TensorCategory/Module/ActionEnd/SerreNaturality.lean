/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:24:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.RelativeSerre

/-! # Naturality of the internal relative Serre isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (ex : IsExactModuleAction C M)
attribute [local instance] additiveRight


theorem evaluate_duality {X : C} {m n : M} (g : X ⟶ H n (obj h ex m)) :
    (g ≫ (duality h ex m n).inv) ▷ H m n ≫ ε_ _ _ =
      (lineator (h m) X n).hom ≫ pairing h ex m _ (actingHomEquiv (h n _) X g) := by
  rw [duality_component,Equiv.symm_apply_apply]
  apply (tensorRightHomEquiv X (H m n) ((H m n)ᘁ) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,Equiv.apply_symm_apply,assoc]

theorem mate_ext {X Y : C} {f g : X ⟶ Yᘁ}
    (e : f ▷ Y ≫ ε_ _ _ = g ▷ Y ≫ ε_ _ _) : f = g := by
  have p := congrArg (tensorRightHomEquiv X Y (Yᘁ) (𝟙_ C)) e
  rwa [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation,cancel_mono] at p

theorem duality_post (m : M) {n l : M} (f : n ⟶ l) :
    precompose (h n _) (h l _) f ≫ (duality h ex m n).inv =
      (duality h ex m l).inv ≫ ((functor (h m)).map f)ᘁ := by
  let X := H l (obj h ex m)
  let g := 𝟙 X
  let := lax (h m)
  have e : X ◁ (functor (h m)).map f ≫ (lineator (h m) X l).hom =
      (lineator (h m) X n).hom ≫ (functor (h m)).map (X ⊴ₗ f) :=
    Functor.LaxLeftLinear.μₗ_naturality_right (functor (h m)) X f
  suffices g ≫ precompose (h n _) (h l _) f ≫ (duality h ex m n).inv =
      g ≫ (duality h ex m l).inv ≫ ((functor (h m)).map f)ᘁ by
    rwa [show g = 𝟙 _ from rfl,id_comp,id_comp] at this
  apply mate_ext
  rw [← assoc,← assoc g (duality _ _ _ _).inv,evaluate_duality,homEquiv_precompose,
    pairing_post,← assoc,← e,assoc,← evaluate_duality,comp_whiskerRight (g ≫ _),
    assoc _ (_ ▷ _) (ε_ _ _)]
  erw [rightAdjointMate_comp_evaluation,whisker_exchange_assoc]
  rfl

omit [FiniteAbelianCategory k M] [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem natural_source (X : C) {m n : M} (l : M) (f : m ⟶ n) :
    X ◁ precompose (h m l) (h n l) f ≫ (lineator (h m) X l).hom =
      (lineator (h n) X l).hom ≫ precompose (h m _) (h n _) f := by
  apply (actingHomEquiv (h m _) _).injective
  rw [homEquiv_precompose]
  have ev {u v : M} {U P : C} (a : ModuleInternalHom C u v U) (t : P ⟶ U) :
      actingHomEquiv a P t = t ⊵ₗ u ≫ a.eval := a.homEquiv_eq t
  rw [ev,ev,comp_actionHomLeft,assoc,lineator_eval,lineator_eval]
  have e : precompose (h m l) (h n l) f ⊵ₗ m ≫ (h m l).eval =
      H n l ⊴ₗ f ≫ (h n l).eval := by
    rw [← ev,precompose,Equiv.apply_symm_apply]
  simp [← actionHomRight_comp,e]

theorem duality_pre {m n : M} (l : M) (f : m ⟶ n) :
    (functor (h l)).map ((relative h ex).map f) ≫ (duality h ex n l).inv =
      (duality h ex m l).inv ≫ (precompose (h m l) (h n l) f)ᘁ := by
  let X := H l (obj h ex m)
  let g := 𝟙 X
  suffices g ≫ (functor (h l)).map (map h ex f) ≫ (duality h ex n l).inv =
      g ≫ (duality h ex m l).inv ≫ (precompose (h m l) (h n l) f)ᘁ by
    rw [show g = 𝟙 _ from rfl,id_comp,id_comp] at this
    exact this
  apply mate_ext
  rw [← assoc,← assoc g (duality _ _ _ _).inv,evaluate_duality,homEquiv_postcompose,
    pairing_pre,← assoc,← natural_source,assoc,← evaluate_duality,comp_whiskerRight (g ≫ _),
    assoc _ (_ ▷ _) (ε_ _ _)]
  erw [rightAdjointMate_comp_evaluation,whisker_exchange_assoc]

end CatLib.ActionEnd.Serre
