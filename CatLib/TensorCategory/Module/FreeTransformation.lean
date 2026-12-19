/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:16:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeExtension

/-! # Equivariant transformations on a free module category -/

@[expose] public section
noncomputable section
namespace CatLib.FreeModulePresentation
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CategoryTheory.Prod
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C N]
    [Abelian C] [Abelian M] [Abelian N] [Linear k C] [Linear k M] [Linear k N]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
variable {I : M ⥤ N} (h : IsFree.{v,u} k C I)
    (l : ∀ X : C, rightExactLinear k N N (actionLeft N X))
    (l' : ∀ X : C, rightExactLinear k P P (actionLeft P X))


open Functor.LeftLinear Functor.OplaxLeftLinear

variable {F G : N ⥤ P} [F.LeftLinear C] [G.LeftLinear C]
    (η : I ⋙ F ⟶ I ⋙ G)

omit [Abelian C] [Abelian M] [Abelian N] [Abelian P] in
theorem line_map {X Y : C} {m n : M} (f : X ⟶ Y) (g : m ⟶ n) (F : N ⥤ P) [F.LeftLinear C] :
    μₗ F X (I.obj m) ≫ F.map (f ⊙ₗₘ I.map g) =
      (f ⊙ₗₘ F.map (I.map g)) ≫ μₗ F Y (I.obj n) := by
  rw [actionHom_def,actionHom_def,F.map_comp,← μₗ_naturality_left_assoc,
      Category.assoc,μₗ_naturality_right]

/-- Transport a transformation on the slice to every translate via the lineators. -/
def spread : pair C I ⋙ F ⟶ pair C I ⋙ G where
  app p := δₗ F p.1 (I.obj p.2) ≫ p.1 ⊴ₗ η.app p.2 ≫ μₗ G p.1 (I.obj p.2)
  naturality := by
    rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
    apply (cancel_epi (μₗ F X (I.obj m))).mp
    change _ ≫ F.map (f ⊙ₗₘ I.map g) ≫ δₗ F Y (I.obj n) ≫ Y ⊴ₗ η.app n ≫ μₗ G Y (I.obj n) =
      _ ≫ (δₗ F X (I.obj m) ≫ X ⊴ₗ η.app m ≫ μₗ G X (I.obj m)) ≫ G.map (f ⊙ₗₘ I.map g)
    rw [← Category.assoc,line_map,Category.assoc,μₗ_comp_δₗ_assoc,Category.assoc,Category.assoc,
      μₗ_comp_δₗ_assoc,line_map,← id_actionHom,← id_actionHom,
      ← Category.assoc,← Category.assoc]
    erw [← actionHom_comp,← actionHom_comp,Category.id_comp,Category.comp_id]
    have q : F.map (I.map g) ≫ η.app n = η.app m ≫ G.map (I.map g) := η.naturality g
    erw [q]

variable (t : F ⟶ G)
    (w : ∀ (X : C) (m : M), μₗ F X (I.obj m) ≫ t.app (X ⊙ₗ I.obj m) =
      X ⊴ₗ η.app m ≫ μₗ G X (I.obj m))

include w in
omit [Abelian C] [Abelian M] [Abelian N] [Abelian P] in
theorem atSlice (m : M) : t.app (I.obj m) = η.app m := by
  apply (cancel_epi (λₗ[C] (F.obj (I.obj m))).hom).mp
  conv_lhs => rw [μₗ_unitality F,Category.assoc,t.naturality,← Category.assoc,w,
    Category.assoc,← μₗ_unitality]
  exact (actionUnitIso_hom_naturality _).symm

include w in
omit [Abelian C] [Abelian M] [Abelian N] [Abelian P] in
theorem atPair (X Y : C) (m : M) :
    μₗ F X (Y ⊙ₗ I.obj m) ≫ t.app (X ⊙ₗ Y ⊙ₗ I.obj m) =
      X ⊴ₗ t.app (Y ⊙ₗ I.obj m) ≫ μₗ G X (Y ⊙ₗ I.obj m) := by
  apply (cancel_epi (X ⊴ₗ μₗ F Y (I.obj m))).mp
  apply (cancel_epi (αₗ X Y (F.obj (I.obj m))).hom).mp
  rw [← Category.assoc (X ⊴ₗ μₗ F Y _),← Category.assoc,← μₗ_associativity,
      Category.assoc,t.naturality,← Category.assoc,w,Category.assoc,μₗ_associativity,
      ← actionHomRight_comp_assoc,w,actionHomRight_comp,Category.assoc]
  rw [tensor_actionHomRight,Category.assoc,Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  rfl

include h l l' w in
theorem IsFree.equivariant (rF : rightExactLinear k N P F) (rG : rightExactLinear k N P G) :
    IsModuleNatTrans C t := by
  intro X n
  let a : F ⋙ actionLeft P X ⟶ actionLeft N X ⋙ G := {
    app q := μₗ F X q ≫ t.app (X ⊙ₗ q)
    naturality := by
      intro q r f
      change X ⊴ₗ F.map f ≫ _ = _ ≫ G.map (X ⊴ₗ f)
      rw [μₗ_naturality_right_assoc,Category.assoc,t.naturality] }
  let b : F ⋙ actionLeft P X ⟶ actionLeft N X ⋙ G := {
    app q := X ⊴ₗ t.app q ≫ μₗ G X q
    naturality := by
      intro q r f
      change X ⊴ₗ F.map f ≫ _ = _ ≫ G.map (X ⊴ₗ f)
      rw [← Category.assoc,← actionHomRight_comp,t.naturality,actionHomRight_comp,
        Category.assoc,μₗ_naturality_right,Category.assoc] }
  exact NatTrans.congr_app (h.product.hom_ext (rightExactLinear_comp k P rF (l' X))
    (rightExactLinear_comp k P (l X) rG) (a := a) (b := b)
    (fun p => atPair η t w X p.1 p.2)) n

end CatLib.FreeModulePresentation
