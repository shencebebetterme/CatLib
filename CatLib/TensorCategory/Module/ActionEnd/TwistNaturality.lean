/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:36:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreLineator
public import CatLib.TensorCategory.Module.ActionEnd.SerreNaturality

/-! # Naturality of the twisted tensor comparison -/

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


def close (X : C) {T : C} (b : T ⊗ X ⟶ (doubleDual C).obj X) : T ⟶ 𝟙_ C :=
  tensorRightHomEquiv T X (Xᘁ) ((Xᘁ)ᘁ) b ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)

theorem close_slide {T X Y : C} (b : T ⊗ Y ⟶ (doubleDual C).obj X) (f : X ⟶ Y) :
    close Y (b ≫ (doubleDual C).map f) = close X (T ◁ f ≫ b) := by
  unfold close
  rw [tensorRightHomEquiv_naturality,assoc]
  have p : tensorRightHomEquiv T X (Xᘁ) ((Xᘁ)ᘁ) (T ◁ f ≫ b) =
      tensorRightHomEquiv T Y (Yᘁ) ((Xᘁ)ᘁ) b ≫ ((Xᘁ)ᘁ) ◁ fᘁ := by
    dsimp [tensorRightHomEquiv]
    rw [comp_whiskerRight,assoc,assoc,assoc,← whisker_exchange,
      ← associator_inv_naturality_right_assoc,← whiskerLeft_comp_assoc,
      coevaluation_comp_rightAdjointMate]
    monoidal
  rw [p,assoc]
  exact congrArg (_ ≫ ·) (rightAdjointMate_comp_evaluation (fᘁ))

theorem twist_evaluate {X T : C} {m n : M} (u : n ⟶ (doubleDual C).obj X ⊙ₗ obj h ex m)
    (a : T ⊙ₗ (X ⊙ₗ m) ⟶ n) :
    pair h (duality h ex) (m := X ⊙ₗ m) (u ≫ (twist h ex X m).hom) T a =
      close X ((actingHomEquiv (h m n) _).symm ((αₗ T X m).hom ≫ a) ≫ liftPair h ex _ m n u) := by
  rw [pair_eq,twist_hom,twistEquiv_eq,← assoc,actSource_transpose,
    ← assoc (tensorRightHomEquiv _ _ _ _ _),← tensorRightHomEquiv_naturality]
  rfl

theorem pair_ext {m n : M} {u v : n ⟶ obj h ex m}
    (e : ∀ (T : C) (a : T ⊙ₗ m ⟶ n),
      pair h (duality h ex) u T a = pair h (duality h ex) v T a) : u = v := by
  have p := e _ (h m n).eval
  rw [pair_eval,pair_eval] at p
  exact (serreDuality h _ _ _).injective p

theorem liftPair_tensor {X Y : C} (m : M) (f : X ⟶ Y) :
    liftPair h ex Y m _ (f ⊵ₗ obj h ex m) =
      liftPair h ex X m _ (𝟙 _) ≫ f := by
  apply (cancel_epi (lineator (h m) X (obj h ex m)).hom).mp
  have a := liftPair_action h ex (𝟙 (obj h ex m)) f
  have b := liftPair_action h ex (𝟙 (obj h ex m)) (𝟙 X)
  rw [actionHomRight_id,id_comp] at a
  rw [actionHomRight_id,id_comp,id_actionHomLeft,comp_id] at b
  rw [a,← assoc (lineator ..).hom,b,assoc]

theorem twist_tensor {X Y : C} (m : M) (f : X ⟶ Y) :
    (doubleDual C).map f ⊵ₗ obj h ex m ≫ (twist h ex Y m).hom =
      (twist h ex X m).hom ≫ map h ex (f ⊵ₗ m) := by
  apply pair_ext h ex
  intro T a
  have t := (natural h ex).pre (twist h ex X m).hom (f ⊵ₗ m) a
  refine Eq.trans ?_ t.symm
  rw [twist_evaluate, liftPair_tensor,← assoc,close_slide,
    ← id_comp (twist h ex X m).hom,twist_evaluate]
  congr 1
  change _ = (actingHomEquiv _ _).symm ((αₗ T X m).hom ≫ T ⊴ₗ f ⊵ₗ m ≫ a) ≫ _
  rw [← assoc (T ◁ f)]
  congr 1
  apply (actingHomEquiv (h m _) _).injective
  rw [Equiv.apply_symm_apply]
  erw [Functor.RepresentableBy.homEquiv_comp,Equiv.apply_symm_apply]
  change (T ◁ f) ⊵ₗ m ≫ (αₗ T Y m).hom ≫ a = _
  simp


theorem liftPair_module (X : C) {m n : M} (f : m ⟶ n) :
    liftPair h ex X n _ (X ⊴ₗ map h ex f) =
      precompose (h m _) (h n _) f ≫ liftPair h ex X m _ (𝟙 _) := by
  apply (cancel_epi (lineator (h n) X (obj h ex m)).hom).mp
  have a := liftPair_action h ex (map h ex f) (𝟙 X)
  have b := liftPair_action h ex (𝟙 (obj h ex m)) (𝟙 X)
  rw [id_actionHomLeft,comp_id,comp_id] at a
  rw [actionHomRight_id,id_comp,id_actionHomLeft,comp_id] at b
  have t := pairing_pre h ex (𝟙 (obj h ex m)) f
  rw [id_comp] at t
  rw [a,← assoc (lineator ..).hom,← natural_source,assoc,b,t,whiskerLeft_comp,assoc]

theorem twist_module (X : C) {m n : M} (f : m ⟶ n) :
    (doubleDual C).obj X ⊴ₗ map h ex f ≫ (twist h ex X n).hom =
      (twist h ex X m).hom ≫ map h ex (X ⊴ₗ f) := by
  apply pair_ext h ex
  intro T a
  have t := (natural h ex).pre (twist h ex X m).hom (X ⊴ₗ f) a
  refine Eq.trans ?_ t.symm
  rw [twist_evaluate,liftPair_module,← assoc,
    ← id_comp (twist h ex X m).hom,twist_evaluate]
  congr 2
  apply (actingHomEquiv (h m _) _).injective
  rw [homEquiv_precompose,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change _ = (αₗ T X m).hom ≫ T ⊴ₗ X ⊴ₗ f ≫ a
  simp


variable (j : 𝟭 M ≅ relative h ex)

def untwist (X : C) (m : M) : (doubleDual C).obj X ⊙ₗ m ≅ X ⊙ₗ m :=
  (actionLeft M ((doubleDual C).obj X)).mapIso (j.app m) ≪≫ twist h ex X m ≪≫
    (j.app (X ⊙ₗ m)).symm

theorem untwist_module (X : C) {m n : M} (f : m ⟶ n) :
    (doubleDual C).obj X ⊴ₗ f ≫ (untwist h ex j X n).hom =
      (untwist h ex j X m).hom ≫ X ⊴ₗ f := by
  have t : f ≫ j.hom.app n = j.hom.app m ≫ map h ex f := j.hom.naturality f
  have w : map h ex (X ⊴ₗ f) ≫ j.inv.app (X ⊙ₗ n) = j.inv.app (X ⊙ₗ m) ≫ X ⊴ₗ f :=
    j.inv.naturality (X ⊴ₗ f)
  let Y := (doubleDual C).obj X
  change Y ⊴ₗ f ≫ Y ⊴ₗ j.hom.app n ≫ (twist h ex X n).hom ≫ j.inv.app _ =
    (Y ⊴ₗ j.hom.app m ≫ (twist h ex X m).hom ≫ j.inv.app _) ≫ _
  rw [← actionHomRight_comp_assoc,t,actionHomRight_comp,assoc,← assoc (Y ⊴ₗ map h ex f),
    twist_module h ex X,assoc,w,assoc,assoc]

theorem untwist_tensor {X Y : C} (m : M) (f : X ⟶ Y) :
    (doubleDual C).map f ⊵ₗ m ≫ (untwist h ex j Y m).hom =
      (untwist h ex j X m).hom ≫ f ⊵ₗ m := by
  have w : map h ex (f ⊵ₗ m) ≫ j.inv.app (Y ⊙ₗ m) = j.inv.app (X ⊙ₗ m) ≫ f ⊵ₗ m :=
    j.inv.naturality (f ⊵ₗ m)
  change (doubleDual C).map f ⊵ₗ m ≫ (doubleDual C).obj Y ⊴ₗ j.hom.app m ≫
      (twist h ex Y m).hom ≫ j.inv.app _ =
    ((doubleDual C).obj X ⊴ₗ j.hom.app m ≫ (twist h ex X m).hom ≫ j.inv.app _) ≫ _
  rw [← action_exchange_assoc,← assoc ((doubleDual C).map f ⊵ₗ _)]
  have e : (doubleDual C).map f ⊵ₗ (relative h ex).obj m ≫ (twist h ex Y m).hom =
      (twist h ex X m).hom ≫ map h ex (f ⊵ₗ m) := twist_tensor h ex m f
  rw [e,assoc,w,assoc,assoc]

/-- A natural trivialization of S identifies the double-dual action with
the ordinary action, without imposing a pivot on the base. -/
def untwistAction : doubleDual C ⋙ action k C M ≅ action k C M :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (NatIso.ofComponents (untwist h ex j X) (fun f => untwist_module h ex j X f))) fun f => by
      apply ObjectProperty.hom_ext
      exact NatTrans.ext (funext fun m => untwist_tensor h ex j m f)

end CatLib.ActionEnd.Serre
