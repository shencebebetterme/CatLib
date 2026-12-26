/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:16:29 +08:00
-/
module
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.TensorCategory.Condensation.FreeBraiding
public import CatLib.TensorCategory.LocalModule.Braided

@[expose] public section
/-! # The free module functor is braided monoidal -/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace CatLib.LocalModules
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) (A : D) [MonObj A] [IsCommMonObj A]
  (central : ∀ X, Centralizes (F.obj X) A)

/-- The functor `X ↦ F(X) ⊗ A` with its free action and the locality
witness supplied by the centralization condition. -/
def freeOn : C ⥤ LocalModules A :=
  (IsLocalModule A).lift (F ⋙ (rightModuleMonad A).free)
    (fun X => (isLocalModule_free_iff _ _).mpr (central X))

@[simp] theorem freeOn_carrier (X : C) :
    ((freeOn F A central).obj X).obj.A = F.obj X ⊗ A := rfl

variable [MonoidalCategory C]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Free induction along a tensor functor is monoidal as soon as it lands
in the full subcategory of local modules. -/
instance freeOnMonoidal [F.Monoidal] : (freeOn F A central).Monoidal :=
  monoidalLift (IsLocalModule A) (F ⋙ (rightModuleMonad A).free)
    (fun X => (isLocalModule_free_iff _ _).mpr (central X))

variable [BraidedCategory C] [F.Braided]

/-- On free local modules the braiding is the one on the generators, descended
through the relative tensor quotient. -/
instance freeOnBraided : (freeOn F A central).Braided := by
  let T := rightModuleMonad A
  let H := freeOn F A central
  refine { toMonoidal := freeOnMonoidal F A central, braided := ?_ }
  intro X Y
  have cross := RightModules.freeCotensorator_crossing A (F.obj X) (F.obj Y) (H.obj X).property
  apply ObjectProperty.hom_ext
  open Functor.LaxMonoidal in
    change (μ T.free (F.obj X) (F.obj Y) ≫ T.free.map (μ F X Y)) ≫ T.free.map (F.map (β_ X Y).hom) =
      RightModules.localCrossing _ _ (H.obj X).property ≫
        μ T.free (F.obj Y) (F.obj X) ≫ T.free.map (μ F Y X)
  rw [Category.assoc, ← Functor.map_comp, Functor.LaxBraided.braided, Functor.map_comp]
  apply (cancel_epi (Functor.OplaxMonoidal.δ T.free (F.obj X) (F.obj Y))).mp
  erw [Functor.Monoidal.δ_μ_assoc, reassoc_of% cross, Functor.Monoidal.δ_μ_assoc]
end

section Linear
variable (k : Type*) [Semiring k]
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] (A : D) [MonObj A] [IsCommMonObj A]
  (central : ∀ X, Centralizes (F.obj X) A)

instance freeOnAdditive : (freeOn F A central).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    exact (F ⋙ (rightModuleMonad A).free).map_add

variable [Linear k C] [Linear k D] [MonoidalLinear k D] [F.Linear k]

instance freeOnLinear : (freeOn F A central).Linear k where
  map_smul f a := (IsLocalModule A).hom_ext ((F ⋙ (rightModuleMonad A).free).map_smul a f)

end Linear

section Free

open MonObj

/-- A module map whose underlying morphism is an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_underlying {M N : LocalModules A} (f : M ⟶ N) (hf : IsIso f.hom.f) : IsIso f :=
  letI : IsIso ((forget A).map f) := hf
  isIso_of_reflects_iso f (forget A)

/-- A morphism followed by the unit of the algebra and the action is the morphism. -/
theorem unit_whiskerRight_act (N : LocalModules A) {X : C} (g : X ⟶ N.obj.A) :
    ((ρ_ X).inv ≫ X ◁ η[A]) ≫ g ▷ A ≫ N.obj.a = g := by
  rw [Category.assoc, whisker_exchange_assoc, N.act_one, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
/-- The unit of the algebra followed by the multiplication on `X ⊗ A` is the identity. -/
theorem unit_whiskerRight_mul (X : C) :
    ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, MonObj.one_mul]
  monoidal

omit [BraidedCategory C] in
/-- A morphism out of `X ⊗ A` that commutes with the multiplication on `X ⊗ A` and an action
on its target is induced by its restriction along the unit of the algebra. -/
theorem eq_unit_comp_whiskerRight_act (X : C) {Z : C} (b : Z ⊗ A ⟶ Z) (k : X ⊗ A ⟶ Z)
    (hk : ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ k = k ▷ A ≫ b) :
    k = (((ρ_ X).inv ≫ X ◁ η[A]) ≫ k) ▷ A ≫ b := by
  rw [comp_whiskerRight, Category.assoc, ← hk, ← Category.assoc, ← Category.assoc,
    Category.assoc _ (α_ X A A).hom, unit_whiskerRight_mul, Category.id_comp]

variable [IsCommMonObj A]

/-- The generators of the free module on `X`: the morphism `X ⟶ X ⊗ A` given by the unit of
`A`. -/
def freeGen (X : C) (h : Centralizes X A) : X ⟶ (free A X h).obj.A :=
  (ρ_ X).inv ≫ X ◁ η[A]

/-- On a free module the generators followed by the action are the identity of `X ⊗ A`, so an
isomorphism. -/
theorem isIso_freeGen_whiskerRight_act (X : C) (h : Centralizes X A) :
    IsIso (freeGen X h ▷ A ≫ (free A X h).obj.a) :=
  ⟨⟨𝟙 (X ⊗ A), (Category.comp_id _).trans (unit_whiskerRight_mul X),
    (Category.id_comp _).trans (unit_whiskerRight_mul X)⟩⟩

/-- The module map out of the free module on `X` induced by a morphism `g` from `X` to the
underlying object of a local module: `g ⊗ A` followed by the action. -/
def freeDesc {X : C} (h : Centralizes X A) (N : LocalModules A) (g : X ⟶ N.obj.A) : free A X h ⟶ N :=
  ⟨((rightModuleMonad A).adj.homEquiv X N.obj).symm g⟩

@[reassoc] theorem freeDesc_val {X : C} (h : Centralizes X A) (N : LocalModules A)
    (g : X ⟶ N.obj.A) : (freeDesc h N g).hom.f = g ▷ A ≫ N.obj.a := by
  unfold freeDesc
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[reassoc (attr := simp)]
theorem freeGen_freeDesc {X : C} (h : Centralizes X A) (N : LocalModules A) (g : X ⟶ N.obj.A) :
    freeGen X h ≫ (freeDesc h N g).hom.f = g := by
  rw [freeDesc_val, freeGen, unit_whiskerRight_act]

/-- A module map out of a free module is induced by its restriction to the generators. -/
theorem eq_freeDesc {X : C} (h : Centralizes X A) {N : LocalModules A} (f : free A X h ⟶ N) :
    f = freeDesc h N (freeGen X h ≫ f.hom.f) := by
  apply hom_ext
  rw [freeDesc_val]
  exact eq_unit_comp_whiskerRight_act X N.obj.a f.hom.f (hom_comm f)

/-- Module maps out of a free module that agree on the generators are equal. -/
theorem free_hom_ext {X : C} (h : Centralizes X A) {N : LocalModules A} {f f' : free A X h ⟶ N}
    (w : freeGen X h ≫ f.hom.f = freeGen X h ≫ f'.hom.f) : f = f' := by
  rw [eq_freeDesc h f, eq_freeDesc h f', w]

end Free

variable [IsCommMonObj A]

section Tensor

open MonObj

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product over `A` of the free module on `X` with a local module `N` is `X ⊗ N`:
the morphism `X ⊗ N ⟶ (X ⊗ A) ⊗_A N` given by the generators is an isomorphism.  Its inverse
is induced by the left action of `A` on `N`. -/
theorem isIso_freeGen_whiskerRight_tensorπ (X : C) (h : Centralizes X A) (N : LocalModules A) :
    IsIso (freeGen X h ▷ N.obj.A ≫ tensorπ (free A X h) N) := by
  let T := rightModuleMonad A
  have hi : IsIso (RightModules.freeTensorIso A X N.obj).hom.f :=
    inferInstanceAs (IsIso (T.forget.map (RightModules.freeTensorIso A X N.obj).hom))
  rw [RightModules.freeTensorIso_hom] at hi
  exact hi

/-- The unit of the algebra, as a morphism to the underlying object of the unit local
module. -/
def unitGen (A : C) [MonObj A] [IsCommMonObj A] : 𝟙_ C ⟶ (𝟙_ (LocalModules A)).obj.A :=
  η[A]

/-- The unit of the algebra followed by the action of the unit local module is the left
unitor, so an isomorphism. -/
theorem isIso_unitGen_whiskerRight_act : IsIso (unitGen A ▷ A ≫ (𝟙_ (LocalModules A)).obj.a) :=
  ⟨⟨(λ_ A).inv,
    (by rw [MonObj.one_mul, Iso.hom_inv_id] : (η[A] ▷ A ≫ μ[A]) ≫ (λ_ A).inv = 𝟙 _),
    (by rw [MonObj.one_mul, Iso.inv_hom_id] : (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] = 𝟙 _)⟩⟩

/-- The inverse of the left unitor of local modules is given by the unit of the algebra. -/
theorem leftUnitor_inv_val (M : LocalModules A) :
    (λ_ M).inv.hom.f = (λ_ M.obj.A).inv ≫ unitGen A ▷ M.obj.A ≫ tensorπ (𝟙_ (LocalModules A)) M := by
  have h1 : unitGen A ▷ M.obj.A ≫ tensorπ (𝟙_ (LocalModules A)) M ≫ (λ_ M).hom.hom.f = (λ_ M.obj.A).hom :=
    (congrArg (fun t => η[A] ▷ M.obj.A ≫ t) (tensorπ_leftUnitor M)).trans (lact_one M)
  have key : ((λ_ M.obj.A).inv ≫ unitGen A ▷ M.obj.A ≫ tensorπ (𝟙_ (LocalModules A)) M) ≫
      (λ_ M).hom.hom.f = 𝟙 M.obj.A := by
    rw [Category.assoc, Category.assoc, h1, Iso.inv_hom_id]
  calc (λ_ M).inv.hom.f
      = (((λ_ M.obj.A).inv ≫ unitGen A ▷ M.obj.A ≫ tensorπ (𝟙_ (LocalModules A)) M) ≫ (λ_ M).hom.hom.f) ≫
          (λ_ M).inv.hom.f := by rw [key, Category.id_comp]
    _ = (λ_ M.obj.A).inv ≫ unitGen A ▷ M.obj.A ≫ tensorπ (𝟙_ (LocalModules A)) M := by
        rw [Category.assoc, ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

/-- The inverse of the right unitor of local modules is given by the unit of the algebra. -/
theorem rightUnitor_inv_val (M : LocalModules A) :
    (ρ_ M).inv.hom.f = (ρ_ M.obj.A).inv ≫ M.obj.A ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalModules A)) := by
  have h1 : M.obj.A ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalModules A)) ≫ (ρ_ M).hom.hom.f = (ρ_ M.obj.A).hom :=
    (congrArg (fun t => M.obj.A ◁ η[A] ≫ t) (tensorπ_rightUnitor M)).trans M.act_one
  have key : ((ρ_ M.obj.A).inv ≫ M.obj.A ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalModules A))) ≫
      (ρ_ M).hom.hom.f = 𝟙 M.obj.A := by
    rw [Category.assoc, Category.assoc, h1, Iso.inv_hom_id]
  calc (ρ_ M).inv.hom.f
      = (((ρ_ M.obj.A).inv ≫ M.obj.A ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalModules A))) ≫ (ρ_ M).hom.hom.f) ≫
          (ρ_ M).inv.hom.f := by rw [key, Category.id_comp]
    _ = (ρ_ M.obj.A).inv ≫ M.obj.A ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalModules A)) := by
        rw [Category.assoc, ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

end Tensor

section Functor

open MonObj

variable {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralizes (G.obj d) A)

/-- Generators of the free action on the image of a functor. -/
def freeOnGen (d : D) : G.obj d ⟶ ((freeOn G A h).obj d).obj.A :=
  freeGen (G.obj d) (h d)

/-- The generators of the free modules are natural. -/
@[reassoc]
theorem freeOnGen_map {X Y : D} (f : X ⟶ Y) :
    freeOnGen G h X ≫ ((freeOn G A h).map f).hom.f = G.map f ≫ freeOnGen G h Y :=
  (by rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc] :
    ((ρ_ (G.obj X)).inv ≫ G.obj X ◁ η[A]) ≫ G.map f ▷ A =
      G.map f ≫ (ρ_ (G.obj Y)).inv ≫ G.obj Y ◁ η[A])

/-- Module maps out of `G d ⊗ A` that agree on the generators are equal. -/
theorem freeOn_hom_ext {d : D} {N : LocalModules A} {f f' : (freeOn G A h).obj d ⟶ N}
    (w : freeOnGen G h d ≫ f.hom.f = freeOnGen G h d ≫ f'.hom.f) : f = f' :=
  free_hom_ext (h d) w

/-- The module map out of `G d ⊗ A` induced by a morphism out of `G d`. -/
def freeOnDesc {d : D} (N : LocalModules A) (g : G.obj d ⟶ N.obj.A) :
    (freeOn G A h).obj d ⟶ N :=
  freeDesc (h d) N g

@[reassoc (attr := simp)]
theorem freeOnGen_desc {d : D} (N : LocalModules A) (g : G.obj d ⟶ N.obj.A) :
    freeOnGen G h d ≫ (freeOnDesc G h N g).hom.f = g :=
  freeGen_freeDesc (h d) N g

/-- The underlying object of the free module `G d ⊗ A`. -/
def freeOnObjIso (d : D) : G.obj d ⊗ A ≅ ((freeOn G A h).obj d).obj.A :=
  Iso.refl _

@[reassoc]
theorem freeOnObjIso_hom_desc {d : D} (N : LocalModules A) (g : G.obj d ⟶ N.obj.A) :
    (freeOnObjIso G h d).hom ≫ (freeOnDesc G h N g).hom.f = g ▷ A ≫ N.obj.a :=
  (Category.id_comp _).trans (freeDesc_val (h d) N g)

theorem freeOnGen_whiskerRight_act (d : D) :
    freeOnGen G h d ▷ A ≫ ((freeOn G A h).obj d).obj.a = (freeOnObjIso G h d).hom :=
  unit_whiskerRight_mul (G.obj d)

/-- The natural transformation from `G` to the underlying object of the free module functor,
with components the generators `G d ⟶ G d ⊗ A`. -/
def freeUnit : G ⟶ freeOn G A h ⋙ forget A where
  app d := freeOnGen G h d
  naturality _ _ f := (freeOnGen_map G h f).symm

/-- The module map `G d ⊗ A ⟶ G d ⊗ A` induced by the generators is an isomorphism. -/
theorem isIso_freeUnit_app_whiskerRight_act (d : D) :
    IsIso ((freeUnit G h).app d ▷ A ≫ ((freeOn G A h).obj d).obj.a) :=
  isIso_freeGen_whiskerRight_act (G.obj d) (h d)

end Functor


section Monoidal
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (G : D ⥤ C)
  [G.Monoidal] (h : ∀ d, Centralizes (G.obj d) A)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit on the generators is monoidal by the free–forgetful adjunction. -/
instance freeUnit_isMonoidal : NatTrans.IsMonoidal (freeUnit G h) where
  unit := by
    let T := rightModuleMonad A
    have a : T.η.app (𝟙_ C) ≫ (η T.free).f = ε T.forget := by
      let := T.adj.leftAdjointOplaxMonoidal
      have e := T.adj.unit_app_unit_comp_map_η
      rw [show T.adj.unit.app (𝟙_ C) = T.η.app _ from Category.comp_id _] at e
      exact e
    have e : ε (forget A) = ε T.forget := by
      change ε T.forget ≫ 𝟙 _ = _
      rw [Category.comp_id]
    change ε G ≫ T.η.app _ = ε (forget A) ≫ (ε T.free ≫ T.free.map (ε G)).f
    rw [e, ← a, Category.assoc, ← Monad.Algebra.comp_f, Functor.Monoidal.η_ε_assoc]
    exact T.η.naturality (ε G)
  tensor X Y := by
    let T := rightModuleMonad A
    change μ G X Y ≫ T.η.app _ =
      (T.η.app (G.obj X) ⊗ₘ T.η.app (G.obj Y)) ≫
        μ (forget A) ((freeOn G A h).obj X) ((freeOn G A h).obj Y) ≫
        (μ T.free (G.obj X) (G.obj Y) ≫ T.free.map (μ G X Y)).f
    rw [forget_tensorator]
    erw [← RightModules.unit_freeCotensorator_assoc A (G.obj X) (G.obj Y),
      ← Monad.Algebra.comp_f, Functor.Monoidal.δ_μ_assoc]
    exact T.η.naturality (μ G X Y)

end Monoidal

end
end CatLib.LocalModules
