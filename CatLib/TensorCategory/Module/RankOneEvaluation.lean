/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:43:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.MixedRankOne
public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.PostcompositionExact

/-! # Rank-one evaluation and projective separators under postcomposition -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
namespace RightExactModuleFunctor

variable (k : Type l) [Field k] {A M : Type*} (W : Type*)
    [Category.{v} A] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A]
    [Abelian M] [Linear k M]
    [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction A W]

/-- A separator detects maps of right exact module functors. -/
theorem faithful_evaluation {X : M} (sep : IsSeparator X) :
    (evaluation k A W X).Faithful where
  map_injective {Y Z} {f g} h := by
    let : PreservesFiniteColimits Y.obj.toFunctor := Y.property.1
    let : Y.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ Y.property.1
    have gen : GeneratesByFiniteSums X := fun m => ⟨_, _, FiniteRightAdjoint.epi_basisDesc k X m sep⟩
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact TensorPresentation.natTrans_ext X gen h

end RightExactModuleFunctor

namespace MixedRankOne

variable {k : Type l} [Field k] {A M W : Type*}
    [Category.{v} A] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A]
    [Abelian M] [Linear k M] [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [Abelian W] [Linear k W] [MonoidalLeftAction A W] [LinearModuleCategory A W k]

local notation "R" => RightExactModuleFunctor A M W k
local notation "O" => orbitModuleFunctor (C := A) k

/-- Evaluation at P followed by the covariant Hom out of Z,
represented by F with universal arrow u. -/
def Represents (P : M) (Z : W) (F : R) (u : Z ⟶ F.obj.toFunctor.obj P) : Prop :=
  ∀ G : R, Function.Bijective (fun f : F ⟶ G => u ≫ f.hom.hom.app P)

variable {P : M} {K : RightExactModuleFunctor A M A k}
    (c : AdjunctionData (orbitModuleFunctor (C := A) k P) K)

def arrow (Y : RightExactModuleFunctor A A W k) :
    Y.obj.toFunctor.obj (𝟙_ A) ⟶ ((precompose W K).obj Y).obj.toFunctor.obj P :=
  Y.obj.toFunctor.map (c.adj.unit.app (𝟙_ A) ≫ K.obj.toFunctor.map (λₗ[A] P).hom)

/-- The mate construction gives a universal arrow for every Y. -/
theorem represents (Y : RightExactModuleFunctor A A W k) :
    Represents P (Y.obj.toFunctor.obj (𝟙_ A)) ((precompose W K).obj Y) (arrow c Y) := by
  intro G
  let t := ((c.precomposeAdjunction W).homEquiv Y G).trans <|
    (regularEquivalence k A W).fullyFaithfulFunctor.homEquiv.trans
      (Iso.refl (Y.obj.toFunctor.obj (𝟙_ A)) |>.homCongr (G.obj.toFunctor.mapIso (λₗ[A] P)))
  convert t.bijective using 1
  funext f
  symm
  change (𝟙 _ ≫ ((𝟙 _ ≫ Y.obj.toFunctor.map (c.adj.unit.app (𝟙_ A)) ≫ 𝟙 _) ≫
    f.hom.hom.app ((𝟙_ A) ⊙ₗ P)) ≫ G.obj.toFunctor.map (λₗ[A] P).hom) = _
  rw [Category.id_comp,Category.id_comp,Category.comp_id,Category.assoc,
    ← f.hom.hom.naturality]
  simp only [arrow,Functor.map_comp,Category.assoc]
  rfl


/-- The image of the universal arrow under any right exact module
functor again represents evaluation. No adjoint of J is needed. -/
theorem represents_post (Y : RightExactModuleFunctor A A M k) (J : R) :
    Represents P (J.obj.toFunctor.obj (Y.obj.toFunctor.obj (𝟙_ A)))
      ((postcompose M J).obj ((precompose M K).obj Y))
      (J.obj.toFunctor.map (arrow c Y)) := by
  intro G
  let Z := (postcompose A J).obj Y
  let e : (postcompose M J).obj ((precompose M K).obj Y) ≅ (precompose W K).obj Z :=
    ObjectProperty.isoMk _ (ModuleFunctor.compAssoc K.obj Y.obj J.obj)
  have h := (represents c Z G).comp (e.homCongr (Iso.refl G)).bijective
  convert h using 1 <;> try rfl
  funext f
  change _ = _ ≫ (𝟙 _ ≫ f.hom.hom.app P ≫ 𝟙 _)
  rw [Category.id_comp,Category.comp_id]
  rfl

variable {Z : W} {F : RightExactModuleFunctor A M W k}
    {u : Z ⟶ F.obj.toFunctor.obj P}

theorem Represents.projective (h : Represents P Z F u) (ex : IsExactModuleAction A M)
    [Projective Z] : Projective F := by
  obtain ⟨_,_⟩ := evaluation_exact k W ex P
  constructor
  intro X Y f g _
  let a := Projective.factorThru (u ≫ f.hom.hom.app P) ((evaluation k A W P).map g)
  obtain ⟨b,hb⟩ := (h X).surjective a
  refine ⟨b,(h Y).injective ?_⟩
  change u ≫ b.hom.hom.app P ≫ g.hom.hom.app P = _
  rw [← Category.assoc,show u ≫ b.hom.hom.app P = a from hb]
  exact Projective.factorThru_comp _ _

theorem Represents.separator (h : Represents P Z F u) (p : IsSeparator P)
    (z : IsSeparator Z) : IsSeparator F := by
  let := faithful_evaluation k W (A := A) p
  apply (Preadditive.isSeparator_iff _).mpr
  intro X Y f hf
  apply (evaluation k A W P).map_injective
  rw [Functor.map_zero]
  apply (Preadditive.isSeparator_iff _).mp z
  intro a
  obtain ⟨b,rfl⟩ := (h X).surjective a
  rw [Category.assoc]
  change u ≫ (evaluation k A W P).map (b ≫ f) = _
  rw [hf,Functor.map_zero,comp_zero]

end MixedRankOne
end CatLib
