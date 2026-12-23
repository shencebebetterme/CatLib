/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:12:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreRight

/-! # Internal uniqueness from the two bimodule squares -/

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
    [LinearModuleCategory C M k]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
attribute [local instance] additiveRight
attribute [local instance 2000] RightRigidCategory.rightDual
variable {S T : M ⥤ M} (s : ∀ m n, (H m n)ᘁ ≅ H n (S.obj m))
    (t : ∀ m n, (H m n)ᘁ ≅ H n (T.obj m))

/-- Compatibility of (5.2) with translation in the second argument. -/
def RightSquare : Prop :=
  ∀ (X : C) (m n : M), (s m (X ⊙ₗ n)).inv ≫ (lineator (h m) X n).homᘁ ≫
      (rightDualTensorIso X (H m n)).hom =
    (source h X n (S.obj m)).hom ≫ (s m n).inv ▷ (Xᘁ)

/-- Compatibility with translation in the first argument, using the
direction of the lineator from (5.3). -/
def LeftSquare (w : ∀ (X : C) (m : M), (doubleDual C).obj X ⊙ₗ S.obj m ⟶ S.obj (X ⊙ₗ m)) :
    Prop :=
  ∀ (X : C) (m n : M),
    ((lineator (h n) ((doubleDual C).obj X) (S.obj m)).hom ≫
      (functor (h n)).map (w X m) ≫ (s (X ⊙ₗ m) n).inv) ≫
        (source h X m n).invᘁ ≫ (rightDualTensorIso (H m n) (Xᘁ : C)).hom =
      (doubleDual C).obj X ◁ (s m n).inv

omit [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
/-- Joint faithfulness of the internal Hom functors. -/
theorem hom_ext {m n : M} {u v : m ⟶ n}
    (e : ∀ l, (functor (h l)).map u = (functor (h l)).map v) : u = v := by
  let a := (actingHomEquiv (h m m) (𝟙_ C)).symm (λₗ[C] m).hom
  have w := congrArg (fun f => actingHomEquiv (h m n) (𝟙_ C) (a ≫ f)) (e m)
  dsimp only [a] at w
  rwa [homEquiv_postcompose,homEquiv_postcompose,Equiv.apply_symm_apply,cancel_epi] at w

omit [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem LeftSquare.unique
    {u v : ∀ (X : C) (m : M), (doubleDual C).obj X ⊙ₗ S.obj m ⟶ S.obj (X ⊙ₗ m)}
    (a : LeftSquare h s u) (b : LeftSquare h s v) : u = v := by
  funext X m
  apply hom_ext h
  intro n
  have e := (a X m n).trans (b X m n).symm
  let : IsIso (rightAdjointMate (source h X m n).inv) := (dualIso (source h X m n)).isIso_inv
  rw [cancel_mono,cancel_epi,cancel_mono] at e
  exact e

theorem scalar_compare (m n : M) (v : S.obj m ⟶ T.obj m) (u : n ⟶ S.obj m) :
    serreDuality h t m n (u ≫ v) = serreDuality h s m n u ↔
      (actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ u) ≫
        (functor (h n)).map v ≫ (t m n).inv =
      (actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ u) ≫ (s m n).inv := by
  let a := (actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ u)
  have e : (actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ u ≫ v) =
      a ≫ (functor (h n)).map v := by
    apply (actingHomEquiv (h n _) (𝟙_ C)).injective
    rw [Equiv.apply_symm_apply,homEquiv_postcompose]
    simp [a]
  let d := (tensorRightHomEquiv (𝟙_ C) (H m n) ((H m n)ᘁ) (𝟙_ C)).symm
  have formula {R : M ⥤ M} (r : ∀ m n, (H m n)ᘁ ≅ H n (R.obj m)) (w : n ⟶ R.obj m) :
      serreDuality h r m n w = (λ_ (H m n)).inv ≫ d
        (((actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ w) ≫ (r m n).inv) ≫
          (λ_ _).inv) := by
    let g := (actingHomLinearEquiv k (h n _) (𝟙_ C)).symm (((λₗ[C] n).hom ≫ w) ≫ 𝟙 _)
    change (((λ_ (H m n)).inv ≫ d ((𝟙 _ ≫ g) ≫ (r m n).inv ≫ (λ_ _).inv)) ≫ 𝟙 _) = _
    unfold g
    rw [id_comp,comp_id,comp_id,transpose_linear,assoc]
  rw [formula,formula,e,cancel_epi,d.injective.eq_iff,cancel_mono,assoc]

omit [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem translated_unit (m n : M) (X : C) (u : X ⊙ₗ n ⟶ m) :
    (actingHomEquiv (h (X ⊙ₗ n) m) (𝟙_ C)).symm ((λₗ[C] (X ⊙ₗ n)).hom ≫ u) ≫
        (source h X n m).hom =
      tensorRightHomEquiv (𝟙_ C) X (Xᘁ) _ ((λ_ X).hom ≫ (actingHomEquiv (h n m) X).symm u) := by
  rw [actSource_transpose,transpose_comp,leftUnitor_actionHom,assoc]

variable (hs : SerreNaturality h s) (ht : SerreNaturality h t)

/-- Once the right square holds, the pairing comparison intertwines the
internal Serre isomorphisms at every object, not only the tensor unit. -/
theorem comparison_internal (a : RightSquare h s) (b : RightSquare h t) (m n : M) :
    (functor (h n)).map ((comparison h s t hs ht).hom.app m) ≫ (t m n).inv = (s m n).inv := by
  let X := H n (S.obj m)
  let u := actingHomEquiv (h n _) X (𝟙 X)
  have e := comparison_pair h s t hs ht u _ (h m _).eval
  rw [pair_eval,pair_eval,scalar_compare] at e
  have w := congrArg (· ≫ (lineator (h m) X n).homᘁ ≫ (rightDualTensorIso X (H m n)).hom) e
  simp only [assoc,b X m n,a X m n] at w
  rw [← assoc ((functor _).map _),actSource_post,assoc,← assoc,← assoc _ (source ..).hom,
    translated_unit] at w
  unfold u at w
  erw [Equiv.symm_apply_apply,comp_id,← comp_whiskerRight,← tensorRightHomEquiv_naturality,
    ← tensorRightHomEquiv_naturality,Equiv.apply_eq_iff_eq,cancel_epi] at w
  exact w

include hs ht in
theorem comparison_internal_unique (e : S ⟶ T)
    (he : ∀ m n, (functor (h n)).map (e.app m) ≫ (t m n).inv = (s m n).inv) :
    e = (comparison h s t hs ht).hom := by
  apply comparison_unique
  intro m n u X g
  have w := (scalar_compare h s t m n (e.app m) u).mpr (by rw [he])
  change _ ≫ serreDuality h t m n (u ≫ e.app m) = _ ≫ serreDuality h s m n u
  rw [w]

omit [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
theorem LeftSquare.intertwines
    {u : ∀ (X : C) (m : M), (doubleDual C).obj X ⊙ₗ S.obj m ⟶ S.obj (X ⊙ₗ m)}
    {v : ∀ (X : C) (m : M), (doubleDual C).obj X ⊙ₗ T.obj m ⟶ T.obj (X ⊙ₗ m)}
    (a : LeftSquare h s u) (b : LeftSquare h t v) (e : S ⟶ T)
    (he : ∀ m n, (functor (h n)).map (e.app m) ≫ (t m n).inv = (s m n).inv)
    (X : C) (m : M) :
    u X m ≫ e.app (X ⊙ₗ m) = (doubleDual C).obj X ⊴ₗ e.app m ≫ v X m := by
  apply hom_ext h
  intro n
  let Q := (doubleDual C).obj X
  let := lax (h n)
  have w : Q ◁ (functor (h n)).map (e.app m) ≫ (lineator (h n) Q _).hom =
      (lineator (h n) Q _).hom ≫ (functor (h n)).map (Q ⊴ₗ e.app m) :=
    Functor.LaxLeftLinear.μₗ_naturality_right (functor (h n)) Q (e.app m)
  have r := a X m n
  rw [← he m n,whiskerLeft_comp,← b X m n] at r
  let : IsIso (rightAdjointMate (source h X m n).inv) := (dualIso (source h X m n)).isIso_inv
  rw [← assoc (Q ◁ _),cancel_mono,← assoc (Q ◁ _),w,assoc,cancel_epi,← he,← assoc,← assoc,cancel_mono] at r
  rw [Functor.map_comp,Functor.map_comp]
  exact r

section Exact
variable [FiniteAbelianCategory k M] (ex : IsExactModuleAction C M)

theorem duality_right : RightSquare h (duality h ex) := by
  intro X m n
  have e := right_square h ex (m := m) (n := n) (X := X) (𝟙 _)
  rw [id_comp,id_comp] at e
  exact e

theorem duality_left :
    LeftSquare h (duality h ex) (fun X m => (twist h ex X m).hom) := left_square h ex

/-- Of all possible families of comparison maps, exactly one makes
the first-variable square commute. Its entries are isomorphisms. -/
theorem unique_twist :
    ∃! w : ∀ (X : C) (m : M), (doubleDual C).obj X ⊙ₗ obj h ex m ⟶ obj h ex (X ⊙ₗ m),
      LeftSquare h (duality h ex) w := by
  refine ⟨fun X m => (twist h ex X m).hom,duality_left h ex,fun w hw => ?_⟩
  exact LeftSquare.unique h _ hw (duality_left h ex)

end Exact
end CatLib.ActionEnd.Serre
