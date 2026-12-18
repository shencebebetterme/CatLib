/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:16:29 +08:00
-/
module

public import CatLib.FusionCategory.ImageDecomposition
public import CatLib.FusionCategory.CondensationInduction
public import CatLib.TensorCategory.Condensation.FreeBraiding
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Free local modules along a centralizing functor

For a braided functor `F : C ⥤ E` centralizing a commutative algebra `A`,
free induction lands in `E_A⁰` and preserves the braiding. When `F` is
fully faithful, `C` is nondegenerate and `A` is connected, the local
functor is fully faithful as well. Indeed, `F(C)` meets its centralizer
only in the unit sector, so `Hom(FX,FY ⊗ A) ≅ Hom(X,Y)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

namespace LocalModules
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

variable [MonoidalCategory C] [BraidedCategory C] [F.Braided]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- On free local modules the braiding is the one on the generators, descended
through the relative tensor quotient. -/
instance freeOnBraided : (freeOn F A central).Braided := by
  let T := rightModuleMonad A
  let H := freeOn F A central
  let m : H.Monoidal := monoidalLift (IsLocalModule A) (F ⋙ T.free)
    (fun X => (isLocalModule_free_iff _ _).mpr (central X))
  refine { toMonoidal := m, braided := ?_ }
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

universe u
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type u) [Field k] [IsAlgClosed k] {C D : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (A : D) [MonObj A] [IsCommMonObj A]
  (central : ∀ X, Centralizes (F.obj X) A)

instance freeOnAdditive : (freeOn F A central).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change F.map (f + g) ▷ A = F.map f ▷ A + F.map g ▷ A
    simp

instance freeOnLinear : (freeOn F A central).Linear k where
  map_smul := by
    intro X Y f a
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change F.map (a • f) ▷ A = a • (F.map f ▷ A)
    simp

variable (ff : F.FullyFaithful) (nd : IsMugerNondegenerate C)

omit [MonObj A] [IsCommMonObj A] in
include ff nd central in
/-- The dimension of the free-generator Hom space factors as
`dim Hom(FX,FY ⊗ A) = dim Hom(𝟙,A) * dim Hom(X,Y)`. -/
theorem freeOn_hom_finrank (X Y : C) :
    Module.finrank k (F.obj X ⟶ F.obj Y ⊗ A) =
      Module.finrank k (𝟙_ D ⟶ A) * Module.finrank k (X ⟶ Y) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass D)
  let S := FusionImage.classes k F ff
  have ns := FusionImage.nondegenerate_image k F ff nd
  have hx (V : C) : S.property (F.obj V) := (FusionImage.property k F ff _).mpr (F.obj_mem_essImage V)
  have ha : S.centralizer.property A := by
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
    intro Z hz
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k F ff _).mp hz
    exact (central V).symm.of_mono_right e.inv
  have hu : S.centralizer.property (𝟙_ D) := by
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
    exact fun Z _ => Centralizes.unit_left Z
  let := FusionCategory.simpleUnit (C := D) k
  let e := LinearEquiv.ofBijective (F.mapLinearMap k) (ff.map_bijective X Y)
  rw [(Linear.homCongr k (λ_ (F.obj X)).symm (β_ (F.obj Y) A)).finrank_eq,
    ClosedSimpleClasses.tensorProduct_hom_finrank
      (fun i t s => ClosedSimpleClasses.eq_unit_of_mem_centralizer ns i s t) hu (hx X) ha (hx Y),
    ← simple_hom_finrank_swap k (𝟙_ D) A, e.finrank_eq]

/-- Postcompose `F(f)` with the free-module unit `FY → FY ⊗ A`. -/
def freeOnGenerator (X Y : C) :
    (X ⟶ Y) →ₗ[k] (F.obj X ⟶ F.obj Y ⊗ A) where
  toFun f := F.map f ≫ (rightModuleMonad A).η.app (F.obj Y)
  map_add' f g := by rw [F.map_add, Preadditive.add_comp]
  map_smul' a f := by rw [F.map_smul, Linear.smul_comp]; rfl

variable (conn : Module.finrank k (𝟙_ D ⟶ A) = 1)

omit [IsCommMonObj A] in
include ff in
theorem freeOnGenerator_bijective_of_finrank (X Y : C)
    (conn : Module.finrank k (𝟙_ D ⟶ A) = 1)
    (dim : Module.finrank k (F.obj X ⟶ F.obj Y ⊗ A) = Module.finrank k (X ⟶ Y)) :
    Function.Bijective (freeOnGenerator k F A X Y) := by
  let L := freeOnGenerator k F A X Y
  have inj : Function.Injective L := by
    intro f g e
    let : Mono (MonObj.one (X := A)) :=
      CentralCondensation.mono_unit_of_finrank_pos k A (by omega)
    let := (tensorLeftAdjunction (F.obj Y) (F.obj Y)ᘁ).isRightAdjoint
    let : Mono ((F.obj Y) ◁ MonObj.one (X := A)) := (tensorLeft (F.obj Y)).map_mono _
    let : Mono ((rightModuleMonad A).η.app (F.obj Y)) :=
      mono_comp (ρ_ (F.obj Y)).inv (F.obj Y ◁ MonObj.one (X := A))
    exact ff.map_injective ((cancel_mono ((rightModuleMonad A).η.app (F.obj Y))).mp e)
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) ?_).mp inj⟩
  exact dim.symm

omit [IsCommMonObj A] in
include ff nd central conn in
/-- Connectedness gives exactly one generator for each original map. -/
theorem freeOnGenerator_bijective (X Y : C) :
    Function.Bijective (freeOnGenerator k F A X Y) := by
  apply freeOnGenerator_bijective_of_finrank k F A ff X Y conn
  rw [freeOn_hom_finrank k F A central ff nd X Y, conn, Nat.one_mul]

/-- A full embedding into the centralizer of the algebra remains full
after induction if free generators have the original Hom dimensions. -/
def freeOnFullyFaithfulOfFinrank
    (dim : ∀ X Y, Module.finrank k (F.obj X ⟶ F.obj Y ⊗ A) = Module.finrank k (X ⟶ Y)) : (freeOn F A central).FullyFaithful := by
  let H := freeOn F A central
  let T := rightModuleMonad A
  let e (X Y : C) : (H.obj X ⟶ H.obj Y) ≃ (F.obj X ⟶ T.obj (F.obj Y)) :=
    (Functor.FullyFaithful.ofFullyFaithful (IsLocalModule A).ι).homEquiv.trans
      (T.adj.homEquiv (F.obj X) (T.free.obj (F.obj Y)))
  have fac {X Y : C} (f : X ⟶ Y) : e X Y (H.map f) = freeOnGenerator k F A X Y f := by
    change T.adj.homEquiv _ _ (T.free.map (F.map f)) = _
    simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
    exact (T.η.naturality (F.map f)).symm
  let i (X Y : C) := Equiv.ofBijective (freeOnGenerator k F A X Y)
    (freeOnGenerator_bijective_of_finrank k F A ff X Y conn (dim X Y))
  exact {
    preimage := fun {X Y} f => (i X Y).symm (e X Y f)
    map_preimage := fun {X Y} f => (e X Y).injective ((fac _).trans ((i X Y).apply_symm_apply _))
    preimage_map := fun {X Y} f => by rw [fac]; exact (i X Y).symm_apply_apply f }

/-- Free local induction remains fully faithful on a nondegenerate braided
subcategory centralizing a connected commutative algebra. -/
def freeOnFullyFaithful : (freeOn F A central).FullyFaithful :=
  freeOnFullyFaithfulOfFinrank k F A central ff conn fun X Y => by
    rw [freeOn_hom_finrank k F A central ff nd X Y, conn, Nat.one_mul]

end LocalModules
end CatLib
