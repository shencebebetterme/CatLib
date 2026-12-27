/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:14:42 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndValue
public import CatLib.TensorCategory.Module.RelativeMiddleGenerator
public import CatLib.TensorCategory.Module.FiniteBimoduleGenerator

/-! # Projective generators for endomorphisms of a relative product

A pair of free endofunctors on projective generators induces a projective
endomorphism of the relative product. Over an indecomposable middle
category that endomorphism is also a separator.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe v u

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max v u,v} k C D} {N : FiniteBimoduleCategory.{max v u,v} k D E}
    {P : FiniteBimoduleCategory.{max v u,v} k C E}
    (T : BimoduleTensorProduct.{v,max v u} k C D E M.carrier N.carrier P.carrier)
    {m : M.carrier} {F : M.endCat} {f : m ⟶ (M.eval m).obj F}
    {n : N.carrier} {H : P.endCat} {G : N.endCat} {g : n ⟶ (N.eval n).obj G}

local notation "B" => T.tensor.obj
local notation "U" => (M.endEmbedding.obj F).unmop.toFunctor
local notation "V" => (P.endEmbedding.obj H).unmop.toFunctor
local notation "R" => (T.toRelativeDeligneTensorProduct.middle m n).obj
local notation "A" x:max y:max => (B).toFunctor.obj (x,y)
local notation "J" => (endTensor T).obj (F,G)
local notation "φ" b:max => EndFamily.restrict (T := T) (F := F) (G := G) b

open Limits Category
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd
set_option synthInstance.maxHeartbeats 120000

local notation "S" => T.toRelativeDeligneTensorProduct

/-- Evaluate a bimodule endomorphism on the full insertion functor. -/
def middleEvaluation :
    P.endCat ⥤ RightExactLinearFunctor k D P.carrier where
  obj X := ⟨(R) ⋙ P.underlying.obj X, rightExactLinear_comp k P.carrier
    ((S).middle m n).property (P.underlying_rightExact X)⟩
  map a := ObjectProperty.homMk (CategoryTheory.Functor.whiskerLeft (R) (P.underlying.map a))
  map_id _ := ObjectProperty.hom_ext _ (NatTrans.ext (by funext; rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (by funext; rfl))

local notation "L" => middleEvaluation T (m := m) (n := n)

theorem middleEvaluation_preservesEpi : (L).PreservesEpimorphisms where
  preserves {X Y} e _ := by
    constructor
    intro Z a b h
    apply ObjectProperty.hom_ext
    ext d
    apply (cancel_epi ((P.eval ((R).obj d)).map e)).mp
    exact NatTrans.congr_app (congrArg (fun z => z.hom) h) d

theorem endValue_comp {K : P.endCat} (a : (J) ⟶ H) (b : H ⟶ K) :
    endValue T f g (a ≫ b) = endValue T f g a ≫ ((L).map b).hom := by
  ext d
  simp only [endValue_app, EndFamily.slice, EndFamily.restrict_app, P.underlying.map_comp,
    NatTrans.comp_app, assoc]
  rfl

variable [IsAlgClosed k] [Projective m] [Projective n]

theorem IsFreeEnd.endTensor_projective (p : IsFreeEnd F f) (q : IsFreeEnd G g) :
    Projective (J) where
  factors {X Y} a b e := by
    let := middleEvaluation_preservesEpi T (m := m) (n := n)
    let := (S).projective_middle m n
    let u : (S).middle m n ⟶ (L).obj Y := ObjectProperty.homMk (endValue T f g a)
    obtain ⟨v,h⟩ := Projective.factors u ((L).map b)
    obtain ⟨r, w⟩ := (p.endValue_bijective T q X).2 v.hom
    refine ⟨r, (p.endValue_bijective T q Y).1 ?_⟩
    rw [endValue_comp, w]
    exact congrArg (fun z => z.hom) h

theorem IsFreeEnd.endTensor_separator (p : IsFreeEnd F f) (q : IsFreeEnd G g)
    (hm : IsSeparator m) (hn : IsSeparator n) (hd : IsIndecomposableMultitensorCategory D) :
    IsSeparator (J) := by
  let := p.endTensor_projective T q
  apply isSeparator_of_detects_zero
  intro X h
  let := ((L).obj X).property.2
  let : PreservesFiniteColimits ((L).obj X).obj := ((L).obj X).property.1
  have w : IsZero (((L).obj X).obj.obj (𝟙_ D)) := by
    apply (S).middle_rex_detection hm hn hd
    intro a
    obtain ⟨b,rfl⟩ := (p.endValue_bijective T q X).2 a
    change endValue T f g b = 0
    rw [h b]
    ext d
    rw [endValue_app]
    change _ ≫ _ ≫ (φ (0 : (J) ⟶ X)).app _ _ = 0
    rw [EndFamily.restrict_app]
    change _ ≫ _ ≫ _ ≫ (P.eval _).map (0 : (J) ⟶ X) = _
    simp
  let z := ((B).first n).mapIso (ρᵣ[D] m)
  have u : IsZero ((P.eval (A m n)).obj X) :=
    w.of_iso ((P.underlying.obj X).mapIso z).symm
  let := P.eval_faithful (A m n) ((S).pair_separator hm hn)
  rw [IsZero.iff_id_eq_zero]
  exact (P.eval (A m n)).map_injective (u.eq_of_src _ _)

end CatLib.FiniteBimoduleCategory
