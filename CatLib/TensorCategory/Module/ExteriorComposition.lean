/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:48:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.RankOneEvaluation
public import CatLib.CategoryTheory.Abelian.DeligneRecognition
public import CatLib.CategoryTheory.Abelian.DeligneFunctor

/-! # Exterior products with module endofunctors -/

@[expose] public section
noncomputable section
namespace CatLib.MixedRankOne
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CategoryTheory.Prod TensorProduct MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A M W L Q : Type*}
    [Category.{v} A] [Category.{v} M] [Category.{v} W]
    [Category.{v} L] [Category.{v} Q] [FiniteTensorCategory k A]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian Q] [Linear k Q] [FiniteAbelianCategory k Q]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction A W] [LinearModuleCategory A W k]
    {V : DeligneTensorProduct.{v,max (v+1) l} k L M W}

local notation "R" => RightExactModuleFunctor A M W k
local notation "D" => RightExactModuleFunctor A M M k
/-- Compatibility of an action with the second factor of the exterior
product, including naturality of the lineator in the first factor. -/
structure ExteriorAction (A : Type*) [Category.{v} A] [FiniteTensorCategory k A]
    [MonoidalLeftAction A M] [MonoidalLeftAction A W]
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W) where
  linear (x : L) : ((Functor.curry.obj V.tensor.obj).obj x).LeftLinear A
  comm {x y : L} (f : x ⟶ y) :
    letI := linear x
    letI := linear y
    IsModuleNatTrans A ((Functor.curry.obj V.tensor.obj).map f)

theorem check_rightExact {B : Type*} [Category* B] [Abelian B] [Linear k B]
    (ex : IsExactModuleAction A M) (F : B ⥤ R)
    (f : ∀ m : M, rightExactLinear k B W (F ⋙ evaluation k A W m)) :
    letI := RightExactModuleFunctor.abelian k A M W
    rightExactLinear k B R F := by
  let := RightExactModuleFunctor.abelian k A M W
  obtain ⟨X,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  obtain ⟨_,_⟩ := evaluation_exact k W ex X
  let := faithful_evaluation k W (A := A) sep
  let E := evaluation k A W X
  let : PreservesFiniteColimits (F ⋙ E) := (f X).1
  let : (F ⋙ E).Linear k := (f X).2
  let : E.ReflectsIsomorphisms := ⟨fun f _ => by
    have : Mono f := E.mono_of_mono_map inferInstance
    have : Epi f := E.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩
  refine ⟨preservesFiniteColimits_of_reflects_of_preserves F E,⟨?_⟩⟩
  intro Y Z a r
  apply E.map_injective
  rw [E.map_smul]
  exact (F ⋙ E).map_smul r a

namespace ExteriorAction

variable (h : ExteriorAction A V) (G : Q ≌ RightExactModuleFunctor A M M k)

def inclusion : L ⥤ R where
  obj x := ⟨{ toFunctor := (Functor.curry.obj V.tensor.obj).obj x, linear := h.linear x },V.tensor.property.2 x⟩
  map f := ObjectProperty.homMk ⟨_,h.comm f⟩
  map_id x := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (Functor.curry.obj V.tensor.obj).map_id x
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (Functor.curry.obj V.tensor.obj).map_comp f g

/-- The pair (q,x) acts on m by x ⊠ q(m). -/
def exterior : Q × L ⥤ R :=
  (G.functor.prod h.inclusion) ⋙
    Functor.uncurry.obj (RightExactModuleFunctor.composition k A M M W).flip

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k W] [FiniteAbelianCategory k L]
    [Abelian Q] [Linear k Q] [FiniteAbelianCategory k Q]
    [LinearModuleCategory A M k] [LinearModuleCategory A W k] in
theorem exterior_map {X Y : Q} {x y : L} (f : X ⟶ Y) (g : x ⟶ y) (m : M) :
    (h.exterior G |>.map (f ×ₘ g)).hom.hom.app m =
      V.tensor.obj.map (g ×ₘ (G.functor.map f).hom.hom.app m) := by
  change V.tensor.obj.map (𝟙 x ×ₘ (G.functor.map f).hom.hom.app m) ≫
    V.tensor.obj.map (g ×ₘ 𝟙 _) = _
  simp [← V.tensor.obj.map_comp]

variable [G.functor.Linear k]

def pairing (ex : IsExactModuleAction A M) :
    letI := RightExactModuleFunctor.abelian k A M W
    RightExactBilinearFunctor k Q L R := by
  let := RightExactModuleFunctor.abelian k A M W
  refine ⟨h.exterior G,fun x => check_rightExact ex _ ?_,fun X => check_rightExact ex _ ?_⟩
  · intro m
    let E := evaluation k A M m
    obtain ⟨_,_⟩ := evaluation_exact k M ex m
    have re : rightExactLinear k Q M (G.functor ⋙ E) :=
      ⟨inferInstanceAs (PreservesFiniteColimits (G.functor ⋙ E)),inferInstance⟩
    refine rightExactLinear_of_iso (rightExactLinear_comp k W re (V.tensor.property.2 x)) ?_
    refine NatIso.ofComponents (fun X => Iso.refl _) ?_
    intro X Y f
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    exact (h.exterior_map G f (𝟙 x) m).symm
  · intro m
    refine rightExactLinear_of_iso (V.tensor.property.1 ((G.functor.obj X).obj.toFunctor.obj m)) ?_
    refine NatIso.ofComponents (fun x => Iso.refl _) ?_
    intro x y f
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    have eq := h.exterior_map G (𝟙 X) f m
    rw [G.functor.map_id] at eq
    exact eq.symm

end ExteriorAction

end CatLib.MixedRankOne
