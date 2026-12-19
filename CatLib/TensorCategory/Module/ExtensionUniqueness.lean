/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:14:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionMonoidal

/-! # Monoidal uniqueness of extensions along a generating slice -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] endofunctorMonoidalCategory
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    (i : A ⥤ B) [i.Monoidal]

variable (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
local notation "D" => DualModuleCategory A M k
local notation "E" => DualModuleCategory B N k
set_option quotPrecheck false
local notation "J" => (letI := RestrictAction.action i N; I.obj.toFunctor)
variable [(orbit i I).IsEquivalence]
local notation "R" => orbit i I
local notation "L" => lift i I
local notation "v₀" => atSlice i I
local notation "μ₀" => mul i I
local notation "ε₀" => unit i I

abbrev underlying : M ⥤ N := J

open Functor.LaxMonoidal
local notation "T₀" => (letI := RestrictAction.action i N; unmopFunctor _ ⋙ postcompose M I)

section
variable {P : Type*} [Category* P] [MonoidalCategory P]
    (G : P ⥤ DualModuleCategory A M k) [G.Monoidal]
    (F : P ⥤ DualModuleCategory B N k) [F.Monoidal]
    (t : ∀ X : P, (underlying i I) ⋙ (F.obj X).unmop.obj.toFunctor ≅
        (G.obj X).unmop.obj.toFunctor ⋙ (underlying i I))

/-- A tensor functor with a coherent comparison on the generating slice
agrees monoidally with the lift. -/
theorem unique_over
    (lin : letI := RestrictAction.action i N
      ∀ X, IsModuleNatTrans A (F := ((R).obj (F.obj X)).obj.toFunctor)
        (G := ((T₀).obj (G.obj X)).obj.toFunctor) (t X).hom)
    (nat : ∀ {X Y} (g : X ⟶ Y) m,
      (F.map g).unmop.hom.hom.app ((J).obj m) ≫ (t Y).hom.app m =
        (t X).hom.app m ≫ (J).map ((G.map g).unmop.hom.hom.app m))
    (one : ∀ m, (ε F).unmop.hom.hom.app ((J).obj m) ≫ (t (𝟙_ P)).hom.app m =
      (J).map ((ε G).unmop.hom.hom.app m))
    (two : ∀ X Y m, (μ F X Y).unmop.hom.hom.app ((J).obj m) ≫ (t (X ⊗ Y)).hom.app m =
      (F.obj X).unmop.obj.toFunctor.map ((t Y).hom.app m) ≫
        (t X).hom.app ((G.obj Y).unmop.obj.toFunctor.obj m) ≫ (J).map ((μ G X Y).unmop.hom.hom.app m)) :
    ∃ z : F ≅ G ⋙ (L), z.hom.IsMonoidal ∧
      ∀ X m, (z.hom.app X).unmop.hom.hom.app ((J).obj m) ≫ (v₀ (G.obj X) m).hom = (t X).hom.app m := by
  let := RestrictAction.action i N
  let a : F ⋙ (R) ≅ G ⋙ (T₀) := by
    refine NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (ModuleFunctor.isoMk
      (t X) (lin X) (IsModuleNatTrans.inv (C := A)
        (F := ((R).obj (F.obj X)).obj.toFunctor) (G := ((T₀).obj (G.obj X)).obj.toFunctor)
        (t X) (lin X)))) ?_
    intro X Y g
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact NatTrans.ext (funext (nat g))
  let W := (Functor.whiskeringRight P _ _).obj (R)
  let c : (G ⋙ (L)) ⋙ (R) ≅ G ⋙ (T₀) := Functor.isoWhiskerLeft G (comparison i I)
  let z : F ≅ G ⋙ (L) := W.preimageIso (a ≪≫ c.symm)
  have w (X : P) (m : M) :
      (z.hom.app X).unmop.hom.hom.app ((J).obj m) ≫ (v₀ (G.obj X) m).hom = (t X).hom.app m := by
    have h : W.map z.hom ≫ c.hom = a.hom := by
      unfold z
      rw [Functor.preimageIso_hom,Functor.map_preimage,Iso.trans_hom,Iso.symm_hom,
        Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact NatTrans.congr_app (congrArg (fun g => g.hom.hom) (NatTrans.congr_app h X)) m
  refine ⟨z,?_,w⟩
  constructor
  · apply hom_ext i I
    intro m
    apply (cancel_mono (v₀ (G.obj (𝟙_ P)) m).hom).mp
    change ((ε F).unmop.hom.hom.app ((J).obj m) ≫
      (z.hom.app (𝟙_ P)).unmop.hom.hom.app ((J).obj m)) ≫ _ =
        ((ε₀).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (ε G)).unmop.hom.hom.app ((J).obj m)) ≫ _
    rw [Category.assoc,w,one,Category.assoc,natural,← Category.assoc,unit_app]
    exact (Category.id_comp _).symm
  · intro X Y
    apply hom_ext i I
    intro m
    apply (cancel_mono (v₀ (G.obj (X ⊗ Y)) m).hom).mp
    change ((μ F X Y).unmop.hom.hom.app ((J).obj m) ≫
      (z.hom.app (X ⊗ Y)).unmop.hom.hom.app ((J).obj m)) ≫ _ =
        (((F.obj X).unmop.obj.toFunctor.map ((z.hom.app Y).unmop.hom.hom.app ((J).obj m)) ≫
          (z.hom.app X).unmop.hom.hom.app (((L).obj (G.obj Y)).unmop.obj.toFunctor.obj ((J).obj m))) ≫
        ((μ₀ (G.obj X) (G.obj Y)).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (μ G X Y)).unmop.hom.hom.app ((J).obj m))) ≫ _
    have n := (z.hom.app X).unmop.hom.hom.naturality (v₀ (G.obj Y) m).hom
    dsimp only [Functor.comp_obj] at n
    rw [Category.assoc,w,two,Category.assoc,Category.assoc,Category.assoc,natural,← Category.assoc
      ((μ₀ _ _).hom.unmop.hom.hom.app _),mul_app,Category.assoc,← Category.assoc
      ((z.hom.app X).unmop.hom.hom.app _),
      ← n,Category.assoc,← Category.assoc ((z.hom.app X).unmop.hom.hom.app _),w,
      ← Category.assoc ((F.obj X).unmop.obj.toFunctor.map
        ((z.hom.app Y).unmop.hom.hom.app ((J).obj m))),← CategoryTheory.Functor.map_comp,w]

end

variable (F : DualModuleCategory A M k ⥤ DualModuleCategory B N k) [F.Monoidal]
    (t : ∀ X : DualModuleCategory A M k, (underlying i I) ⋙ (F.obj X).unmop.obj.toFunctor ≅
        X.unmop.obj.toFunctor ⋙ (underlying i I))


/-- A tensor functor with a coherent comparison on the generating slice
agrees monoidally with the lift. -/
theorem unique
    (lin : letI := RestrictAction.action i N
      ∀ X, IsModuleNatTrans A (F := ((R).obj (F.obj X)).obj.toFunctor)
        (G := ((T₀).obj X).obj.toFunctor) (t X).hom)
    (nat : ∀ {X Y} (g : X ⟶ Y) m,
      (F.map g).unmop.hom.hom.app ((J).obj m) ≫ (t Y).hom.app m =
        (t X).hom.app m ≫ (J).map (g.unmop.hom.hom.app m))
    (one : ∀ m, (ε F).unmop.hom.hom.app ((J).obj m) ≫ (t (𝟙_ (D))).hom.app m = 𝟙 _)
    (two : ∀ X Y m, (μ F X Y).unmop.hom.hom.app ((J).obj m) ≫ (t (X ⊗ Y)).hom.app m =
      (F.obj X).unmop.obj.toFunctor.map ((t Y).hom.app m) ≫
        (t X).hom.app (Y.unmop.obj.toFunctor.obj m)) :
    ∃ z : F ≅ (L), z.hom.IsMonoidal ∧
      ∀ X m, (z.hom.app X).unmop.hom.hom.app ((J).obj m) ≫ (v₀ X m).hom = (t X).hom.app m := by
  refine (unique_over i I (𝟭 _) F t lin nat ?_ ?_).elim ?_
  rotate_left 2
  rintro z ⟨h,w⟩
  · refine ⟨z ≪≫ Functor.leftUnitor _,?_,?_⟩
    · simp only [Iso.trans_hom]
      infer_instance
    · intro X m
      simp only [Iso.trans_hom,NatTrans.comp_app,Functor.leftUnitor_hom_app]
      erw [Category.comp_id]
      exact w X m
  · intro m
    erw [one,show (ε (𝟭 (D))).unmop.hom.hom.app m = 𝟙 m from rfl,CategoryTheory.Functor.map_id]
    rfl
  · intro X Y m
    erw [two,show (μ (𝟭 (D)) X Y).unmop.hom.hom.app m = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id,Category.comp_id]
    rfl

end CatLib.ExtensionLift
