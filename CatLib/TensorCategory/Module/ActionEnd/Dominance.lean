/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:58:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Adjunction
public import CatLib.TensorCategory.Module.Dimension.Internal
public import CatLib.TensorCategory.Module.InternalGenerator
public import CatLib.CategoryTheory.Abelian.BasicFiber

/-! # Dominance of the action and faithfulness of its right adjoint -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe v
variable (k : Type*) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]

/-- The right adjoint is left exact and preserves epimorphisms, hence exact.
The proof uses only the pointwise computation of finite colimits in Rex. -/
theorem exact [IsAlgClosed k] (ex : IsExactModuleAction C M)
    {R : RightExactLinearFunctor k M M ⥤ C} (a : action k C M ⊣ R) :
    PreservesFiniteLimits R ∧ R.PreservesEpimorphisms := by
  let := a.isRightAdjoint
  let : (action k C M).PreservesProjectiveObjects :=
    ⟨fun {P} hp => projective_action k C M (split_of_isAlgClosed M k) ex P⟩
  exact ⟨inferInstance,Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects a⟩

variable {C M} [IsAlgClosed k] {R : RightExactLinearFunctor k M M ⥤ C}
    (a : action k C M ⊣ R) (t : TransitiveAction C M)

include a t in
theorem counit_cover (F : RightExactLinearFunctor k M M) (i : SimpleClass M) :
    Epi ((a.counit.app F).hom.app ((SimpleProjectiveCovers.choose k M).obj i)) := by
  let P := SimpleProjectiveCovers.choose k M
  have ex := ModuleWeight.exact k t
  obtain ⟨X,p,ep⟩ := (ModuleInternalHom.generator_iff_composition_factors k ex i.rep).mpr
    (fun j => t _ (Simple.not_isZero i.rep) j.rep) (F.obj.obj (P.obj i))
  obtain ⟨Q⟩ := EnoughProjectives.presentation X
  let L := actionLeft M Q.p
  let : PreservesFiniteColimits L := (actionLeft_exact Q.p).2
  let : PreservesFiniteLimits L := (actionLeft_exact Q.p).1
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor M M _ F.property.1
  let : F.obj.Linear k := F.property.2
  let (j : SimpleClass M) : Projective (L.obj j.rep) := ex Q.p Q.projective j.rep
  let (j : SimpleClass M) : Epi (P.π j) := (P.isCover j).epi
  let s (j : SimpleClass M) := Projective.factorThru (𝟙 (L.obj j.rep)) (L.map (P.π j))
  have hs (j : SimpleClass M) : s j ≫ L.map (P.π j) = 𝟙 _ := Projective.factorThru_comp _ _
  let q : L.obj i.rep ⟶ F.obj.obj (P.obj i) := (actionRight C i.rep).map Q.f ≫ p
  let v : ∀ j : SimpleClass M, L.obj j.rep ⟶ F.obj.obj (P.obj j) :=
    Function.update (fun _ => 0) i q
  obtain ⟨α,e,_⟩ := P.existsUnique_natTrans k (split_of_isAlgClosed M k) L F.obj s hs v
  obtain ⟨z,rfl⟩ := (homEquiv k a Q.p F).surjective α
  have u := e i
  rw [homEquiv_app, ← assoc, show v i = q from Function.update_self ..] at u
  have : Epi q := epi_comp _ _
  exact epi_of_epi_fac u

include a t in
theorem counit_epi (F : RightExactLinearFunctor k M M) : Epi (a.counit.app F) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let P := SimpleProjectiveCovers.choose k M
  let B := FiniteAbelianCategory.basicGenerator k M
  have gen : GeneratesByFiniteSums B := fun X =>
    ⟨_, _, FiniteRightAdjoint.epi_basisDesc k B X (FiniteAbelianCategory.basicGenerator_isSeparator k M)⟩
  let : PreservesFiniteColimits F.obj := F.property.1
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor M M _ F.property.1
  constructor
  intro G f g e
  apply ObjectProperty.hom_ext
  apply TensorPresentation.natTrans_ext B (F := F.obj) gen
  have eq (i : SimpleClass M) : f.hom.app (P.obj i) = g.hom.app (P.obj i) := by
    let := counit_cover k a t F i
    apply (cancel_epi ((a.counit.app F).hom.app (P.obj i))).mp
    exact congrArg (fun r : (action k C M).obj (R.obj F) ⟶ G => r.hom.app (P.obj i)) e
  let := Fintype.ofFinite (SimpleClass M)
  have total : ∑ i, F.obj.map (biproduct.π P.obj i) ≫ F.obj.map (biproduct.ι P.obj i) =
      𝟙 (F.obj.obj B) := by
    simp only [← F.obj.map_comp, ← F.obj.map_sum, biproduct.total, F.obj.map_id]
    rfl
  apply (cancel_epi (𝟙 (F.obj.obj B))).mp
  rw [← total, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ ≫ f.hom.app (⨁ P.obj) = _ ≫ g.hom.app (⨁ P.obj)
  erw [assoc,assoc,f.hom.naturality,g.hom.naturality,eq]

include a t in
/-- Theorem 3.4(b). -/
theorem faithful : R.Faithful where
  map_injective {F G} f g e := by
    let := counit_epi k a t F
    apply (cancel_epi (a.counit.app F)).mp
    exact (a.counit.naturality f).symm.trans
      ((congrArg (fun w => (action k C M).map w ≫ a.counit.app G) e).trans (a.counit.naturality g))

end CatLib.ActionEnd
