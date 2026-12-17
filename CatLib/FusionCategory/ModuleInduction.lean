/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:11:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.SubcategoryAction
public import CatLib.TensorCategory.Module.RelativeDeligneEvaluation
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.FusionCategory.ModuleSupport

/-! # Inducing a module category along a tensor subcategory

Suppose `N ⊆ M` is a `D`-submodule which generates `M` under `C`.
If all ambient internal Homs between its objects belong to `D`,
the action is a relative Deligne product `C ⊠_D N ≃ M`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] left right
set_option backward.isDefEq.respectTransparency false
universe v u

variable {C M : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Category* M] [MonoidalLeftAction C M]
    (D : ObjectProperty C) [D.IsMonoidal] (N : ObjectProperty M)
    (closed : ∀ (X : D.FullSubcategory) (n : M), N n → N (X.obj ⊙ₗ n))
    {H : N.FullSubcategory → N.FullSubcategory → C}
    (rep : ∀ n q, ModuleInternalHom C n.obj q.obj (H n q)) (mem : ∀ n q, D (H n q))

local notation "T" => balanced D N closed

/-- The evaluation bijection `Hom(X,Y ⊗ [n,q]) ≃ Hom(X ⊙ n,Y ⊙ q)` agrees
with contraction through the balancing of the action. -/
def evaluations :
    letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
    (T).Evaluations := by
  letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
  refine {
    hom := fun n q => ⟨H n q, mem n q⟩
    ev := fun n q => N.homMk (rep n q).eval
    factors := ?_
    bijective := ?_ }
  · intro n q x g
    obtain ⟨a, ha⟩ := (rep n q).homEquiv.surjective g.hom
    rw [(rep n q).homEquiv_eq] at ha
    exact ⟨D.homMk a, N.hom_ext ha⟩
  · intro X Y n q
    let h := (rep n q).actTarget Y (Yᘁ)
    have eq (f : X ⟶ Y ⊗ H n q) :
        (f ⊙ₗₘ 𝟙 n.obj) ≫ (αₗ Y (H n q) n.obj).hom ≫ (𝟙 Y ⊙ₗₘ (rep n q).eval) = h.homEquiv f := by
      rw [h.homEquiv_eq, actionHom_id, id_actionHom]
      change _ = f ⊵ₗ n.obj ≫ h.eval
      rw [actTarget_eval]
    exact (funext eq).symm ▸ (actingHomEquiv h X).bijective

variable (k : Type*) [Field k] [Abelian C] [Abelian M] [Linear k C] [Linear k M]
    [N.ContainsZero] [N.IsClosedUnderKernels] [N.IsClosedUnderCokernels] [N.IsClosedUnderFiniteProducts]
    [LinearModuleCategory C M k] [∀ m : M, Projective m] [∀ n : N.FullSubcategory, Projective n]

omit [RightRigidCategory C] [∀ m : M, Projective m] in
theorem balanced_rightExact :
    letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
    rightExactBalanced D.FullSubcategory C N.FullSubcategory M k (T) := by
  let := fullSubcategoryAction (C := D.FullSubcategory) N closed
  constructor
  · intro n
    let F := actionRight C n.obj
    let e : F ≅ Prod.sectL C n ⋙ (T).toFunctor := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      change (f ⊵ₗ n.obj) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊙ₗₘ 𝟙 n.obj)
      simp)
    exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩
  · intro X
    let F := N.ι ⋙ actionLeft M X
    let e : F ≅ Prod.sectR X N.FullSubcategory ⋙ (T).toFunctor := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro n q f
      change (X ⊴ₗ f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊙ₗₘ f.hom)
      simp)
    let G := Prod.sectR X N.FullSubcategory ⋙ (T).toFunctor
    let : G.Additive := Functor.additive_of_iso e
    exact ⟨(exact_of_all_projective G).2, Functor.linear_of_iso k e⟩

/-- The original action is universal for right exact balanced functors, so
`M` itself realizes the induced module category with its given left action. -/
def induction (dense : ∀ m : M, ∃ (X : C) (n : N.FullSubcategory), Nonempty (Retract m (X ⊙ₗ n.obj))) :
    letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
    RelativeDeligneTensorProduct.{v,u} (C := D.FullSubcategory) (M := C) (N := N.FullSubcategory)
      (P := M) k := by
  letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
  let B : RightExactBalancedFunctor D.FullSubcategory C N.FullSubcategory M k :=
    ⟨T, balanced_rightExact D N closed k⟩
  apply BalancedBifunctor.Evaluations.relativeProduct (R := B) (evaluations D N closed rep mem)
  intro m
  obtain ⟨X,n,h⟩ := dense m
  exact ⟨(X,n), h⟩

end CatLib.SubcategoryAction

namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory Limits MonoidalLeftAction
open scoped MonoidalLeftAction
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M]

/-- A nonzero simple generates every object by a single translate. -/
theorem epi_eval_of_simple (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (i : SimpleClass M)
    {m : M} {X : C} (h : ModuleInternalHom C i.rep m X) : Epi h.eval where
  left_cancellation f g eq := by
    apply Semisimple.map_ext_simple (𝟭 M) (ss m)
    intro j t
    obtain ⟨Y,p,hp⟩ := irr.exists_translate_epi ss i j
    apply (cancel_epi p).mp
    obtain ⟨a, ha⟩ := h.homEquiv.surjective (p ≫ t)
    rw [h.homEquiv_eq] at ha
    change a ⊵ₗ i.rep ≫ h.eval = p ≫ t at ha
    change p ≫ t ≫ f = p ≫ t ≫ g
    rw [← Category.assoc, ← Category.assoc, ← ha, Category.assoc, Category.assoc, eq]

end CatLib.ModuleInternalHom
