/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:46:08 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.MultiplicityMaps
public import CatLib.TensorCategory.Module.StabilizerRepresentation

/-! # Strong monoidality and equivariant maps on a single isotypic component -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor.Stabilizer
open CategoryTheory MonoidalCategory MonoidalLeftAction Category
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped Classical MonoidalLeftAction
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
    [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LocallyFinite k M] [∀ Y : C, (actionLeft M Y).Additive] [∀ Y : C, (actionLeft M Y).Linear k]
    {H : Type*} [Group H] {X : M} (s : Stabilizer (C := C) H X)
local notation "R" => RightExactModuleFunctor C M M k

open Semisimple

variable [IsAlgClosed k] [Simple X]

theorem unit_iso : IsIso (s.unit k) := by
  let L : k →ₗ[k] (X ⟶ X) := LinearMap.toSpanSingleton k _ (𝟙 X)
  have bij : Function.Bijective L := by
    refine ⟨fun a b e => ?_,fun f => endomorphism_simple_eq_smul_id k f⟩
    exact smul_left_injective k (show 𝟙 X ≠ 0 from fun h =>
      Simple.not_isZero X (Limits.IsZero.of_mono_eq_zero _ h)) e
  refine @Action.isIso_of_hom_isIso _ _ _ _ _ _ _ ?_
  exact inferInstanceAs (IsIso (LinearEquiv.ofBijective L bij).toFGModuleCatIso.hom)

theorem product_iso (F G : R) (h : Copies X (F.obj.toFunctor.obj X)) :
    IsIso (s.product k F G) := by
  let : G.obj.toFunctor.Linear k := G.property.2
  let : G.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor M M _ G.property.1
  have bij := h.tensor_bijective G.obj.toFunctor (productMap k F G) (fun _ _ => rfl)
  refine @Action.isIso_of_hom_isIso _ _ _ _ _ _ _ ?_
  exact inferInstanceAs (IsIso (LinearEquiv.ofBijective _ bij).toFGModuleCatIso.hom)

/-- Restrict to a tensor category preserving the isotypic component of X. -/
@[instance_reducible] def monoidal {D : Type*} [Category* D] [MonoidalCategory D]
    (J : D ⥤ R) [J.Monoidal] (h : ∀ P, Copies X ((J.obj P).obj.toFunctor.obj X)) :
    (J ⋙ s.functor k).Monoidal := by
  let : IsIso (ε (J ⋙ s.functor k)) := by
    let : IsIso (ε (s.functor k)) := s.unit_iso k
    exact inferInstanceAs (IsIso (ε (s.functor k) ≫ (s.functor k).map (ε J)))
  let : ∀ P Q, IsIso (μ (J ⋙ s.functor k) P Q) := by
    intro P Q
    let : IsIso (μ (s.functor k) (J.obj P) (J.obj Q)) := s.product_iso k _ _ (h P)
    exact inferInstanceAs (IsIso (μ (s.functor k) (J.obj P) (J.obj Q) ≫
      (s.functor k).map (μ J P Q)))
  exact Functor.Monoidal.ofLaxMonoidal _

/-- Intertwiners lift to maps commuting with every translation. -/
theorem intertwiner {F G : R} (h : Copies X (F.obj.toFunctor.obj X))
    (t : (s.functor k).obj F ⟶ (s.functor k).obj G) :
    ∃ u : F.obj.toFunctor.obj X ⟶ G.obj.toFunctor.obj X,
      (∀ f : X ⟶ F.obj.toFunctor.obj X, f ≫ u = t.hom.hom.hom f) ∧
      ∀ a, (s.image F.obj a).hom ≫ u = s.L a ⊴ₗ u ≫ (s.image G.obj a).hom := by
  obtain ⟨u,hu⟩ := h.lift (show (X ⟶ F.obj.toFunctor.obj X) →ₗ[k]
    (X ⟶ G.obj.toFunctor.obj X) from t.hom.hom.hom)
  refine ⟨u,hu,fun a => ?_⟩
  obtain ⟨n,p,i,w⟩ := h
  let A := actionLeft M (s.L a)
  have total := congrArg A.map w
  rw [A.map_sum,A.map_id] at total
  erw [← id_comp ((s.image F.obj a).hom ≫ u),
    ← id_comp (s.L a ⊴ₗ u ≫ (s.image G.obj a).hom),← total,
    Preadditive.sum_comp,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [A.map_comp,assoc,assoc]
  apply congrArg (A.map (p j) ≫ ·)
  have eq : t.hom.hom.hom (s.move F.obj a (i j)) =
      s.move G.obj a (t.hom.hom.hom (i j)) :=
    LinearMap.congr_fun (congrArg (fun z => z.hom.hom) (t.comm a)) (i j)
  erw [← hu,← hu] at eq
  change s.L a ⊴ₗ i j ≫ _ = s.L a ⊴ₗ i j ≫ _
  rw [← assoc,← cancel,assoc,eq,cancel,actionHomRight_comp,assoc]

end CatLib.ModuleFunctor.Stabilizer
