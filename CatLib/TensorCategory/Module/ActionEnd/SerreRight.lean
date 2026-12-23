/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:10:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreLift
public import CatLib.TensorCategory.Module.ActionEnd.SerreUniqueness

/-! # Compatibility of internal Serre duality with both actions -/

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

attribute [local instance 2000] RightRigidCategory.rightDual

theorem dual_tensor_ext {T X Y K : C} (s : X ⊗ Y ⟶ K) (g : T ⟶ Kᘁ) (q : T ⟶ Yᘁ ⊗ Xᘁ)
    (e : T ◁ s ≫ g ▷ K ≫ ε_ K (Kᘁ) = q ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) :
    g ≫ sᘁ ≫ (rightDualTensorIso X Y).hom = q := by
  have p : (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) :=
    rightDualIso_evaluation (RightRigidCategory.rightDual _).exact ExactPairing.tensor
  have t := congrArg (tensorRightHomEquiv T (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (𝟙_ C))
    (show (g ≫ sᘁ ≫ (rightDualTensorIso X Y).hom) ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      q ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) by
      rw [comp_whiskerRight,comp_whiskerRight,assoc,assoc,p,rightAdjointMate_comp_evaluation,
        ← whisker_exchange_assoc,e])
  have l := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (X ⊗ Y) T hasRightDualTensor
  erw [l,l,cancel_mono] at t
  exact t

theorem right_cap {X U T V : C} (f : T ⟶ V ⊗ Xᘁ) (g : V ⟶ Uᘁ) :
    (α_ T X U).inv ≫ ((tensorRightHomEquiv T X (Xᘁ) V).symm f ≫ g) ▷ U ≫ ε_ U (Uᘁ) =
      (f ≫ g ▷ (Xᘁ)) ▷ (X ⊗ U) ≫ ε_ (X ⊗ U) (Uᘁ ⊗ Xᘁ) := by
  have e : (tensorRightHomEquiv T X (Xᘁ) V).symm f ≫ g =
      (tensorRightHomEquiv T X (Xᘁ) (Uᘁ)).symm (f ≫ g ▷ (Xᘁ)) := by
    apply (tensorRightHomEquiv T X (Xᘁ) (Uᘁ)).injective
    rw [tensorRightHomEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [e,ExactPairing.tensor_evaluation]
  dsimp [tensorRightHomEquiv]
  monoidal

omit [FiniteAbelianCategory k M] [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem untranspose_source {X T : C} {m n : M} (u : T ⟶ H (X ⊙ₗ m) n) :
    actingHomEquiv (h m n) _ ((tensorRightHomEquiv T X (Xᘁ) _).symm
      (u ≫ (source h X m n).hom)) =
      (αₗ T X m).hom ≫ actingHomEquiv (h _ n) T u := by
  rw [source_eq,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

/-- Right action square of (B.1), tested on an arbitrary element T. -/
theorem right_square {X T : C} {m n : M} (u : T ⟶ H (X ⊙ₗ n) (obj h ex m)) :
    (u ≫ (duality h ex m (X ⊙ₗ n)).inv) ≫ (lineator (h m) X n).homᘁ ≫
        (rightDualTensorIso X (H m n)).hom =
      (u ≫ (source h X n (obj h ex m)).hom) ≫ (duality h ex m n).inv ▷ (Xᘁ) := by
  apply dual_tensor_ext
  rw [← right_cap,evaluate_duality,evaluate_duality,untranspose_source,pairing_post]
  let := lax (h m)
  have e : (lineator (h m) (T ⊗ X) n).hom ≫ (functor (h m)).map (αₗ T X n).hom =
      (α_ T X (H m n)).hom ≫ T ◁ (lineator (h m) X n).hom ≫ (lineator (h m) T (X ⊙ₗ n)).hom :=
    Functor.LaxLeftLinear.μₗ_associativity (functor (h m)) T X n
  rw [← assoc _ ((functor _).map _),e,assoc,assoc,Iso.inv_hom_id_assoc]

/-- Evaluate the Serre pairing after adding an outer tensor factor. -/
theorem lift_evaluate (Q : C) (m n : M) :
    (lineator (h m) (Q ⊗ H n (obj h ex m)) n).hom ≫
      liftPair h ex Q m _ ((αₗ Q (H n (obj h ex m)) n).hom ≫ Q ⊴ₗ (h n (obj h ex m)).eval) =
      (α_ Q (H n (obj h ex m)) (H m n)).hom ≫
        Q ◁ ((duality h ex m n).inv ▷ H m n ≫ ε_ _ _) ≫ (ρ_ Q).hom := by
  let := lax (h m)
  let V := H n (obj h ex m)
  have e : (lineator (h m) (Q ⊗ V) n).hom ≫ (functor (h m)).map (αₗ Q V n).hom =
      (α_ Q V (H m n)).hom ≫ Q ◁ (lineator (h m) V n).hom ≫ (lineator (h m) Q (V ⊙ₗ n)).hom :=
    Functor.LaxLeftLinear.μₗ_associativity (functor (h m)) Q V n
  have w := liftPair_action h ex (h n (obj h ex m)).eval (𝟙 Q)
  rw [id_actionHomLeft,comp_id,comp_id] at w
  have a := evaluate_duality h ex (m := m) (n := n) (𝟙 V)
  rw [id_comp] at a
  rw [liftPair_precomp,← assoc,e,assoc,assoc,w,a,whiskerLeft_comp,assoc]
  rfl

theorem left_cap {X U V : C} (g : V ⟶ Uᘁ) :
    let Q := (Xᘁ : C)ᘁ
    (α_ (Q ⊗ V) U (Xᘁ)).inv ≫
      ((α_ Q V U).hom ≫ Q ◁ (g ▷ U ≫ ε_ _ _) ≫ (ρ_ Q).hom) ▷ (Xᘁ) ≫ ε_ (Xᘁ) Q =
      (Q ◁ g) ▷ (U ⊗ Xᘁ) ≫ ε_ (U ⊗ Xᘁ) (Q ⊗ Uᘁ) := by
  dsimp only
  rw [ExactPairing.tensor_evaluation]
  monoidal

omit [FiniteAbelianCategory k M] [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem target_eval (X : C) (m n : M) :
    actingHomEquiv (h m (X ⊙ₗ n)) _ (lineator (h m) X n).hom =
      (αₗ X (H m n) m).hom ≫ X ⊴ₗ (h m n).eval :=
  ((h m _).homEquiv_eq _).trans (lineator_eval _ _ _)

/-- Left action square of (B.1). -/
theorem left_square (X : C) (m n : M) :
    ((lineator (h n) ((doubleDual C).obj X) (obj h ex m)).hom ≫
      (functor (h n)).map (twist h ex X m).hom ≫ (duality h ex (X ⊙ₗ m) n).inv) ≫
        (source h X m n).invᘁ ≫ (rightDualTensorIso (H m n) (Xᘁ : C)).hom =
      (doubleDual C).obj X ◁ (duality h ex m n).inv := by
  apply dual_tensor_ext
  rw [← assoc (lineator (h n) _ _).hom,evaluate_duality,homEquiv_postcompose,
    target_eval,pairing_twist,← assoc (lineator ..).hom (source ..).hom,source_target]
  simp only [assoc]
  rw [← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,id_comp,
    ← comp_whiskerRight_assoc,lift_evaluate]
  exact left_cap (duality h ex m n).inv

end CatLib.ActionEnd.Serre
