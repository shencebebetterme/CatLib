/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:13:24 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndFamilyRows
public import CatLib.TwoCategory.Modules.Relative.EndBalance

/-! # Evaluating a tensor of free bimodule endofunctors

On the relative product, a pair of free endofunctors represents
evaluation on the entire middle insertion functor. The map on homs
is given by inserting the two universal elements on the free variables.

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

variable (f g)

def endValue (b : (J) ⟶ H) : (R) ⟶ (R) ⋙ P.underlying.obj H :=
  let a := ModuleFunctor.translates (M.endEmbedding.obj F).unmop.asRight (m₀ := m) f
  let t := CategoryTheory.Functor.whiskerRight a ((B).first n) ≫
    CategoryTheory.Functor.whiskerLeft (actionRight Dᴹᵒᵖ m) ((φ b).slice g)
  CategoryTheory.Functor.whiskerLeft (mopFunctor D) t

theorem endValue_app (b : (J) ⟶ H) (d : D) : (endValue T f g b).app d =
    ((B).first n).map (f ⊵ᵣ d ≫ μₗ (U) (mop d) m) ≫ ((φ b).slice g).app (m ⊙ᵣ d) := rfl

variable {f g}

theorem IsFreeEnd.endValue_bijective (p : IsFreeEnd F f) (q : IsFreeEnd G g) (H : P.endCat) :
    Function.Bijective (endValue T f g (H := H)) := by
  constructor
  · intro b c e
    have v : (φ b).slice g = (φ c).slice g :=
      (p.existsUnique_first T (endValue T f g b)).unique
        ⟨(φ b).left_slice g, fun d => rfl⟩
        ⟨(φ c).left_slice g, fun d => NatTrans.congr_app e.symm d⟩
    apply end_ext_on_pairs T
    intro x y
    have w := EndFamily.ext_of_slice q v x y
    rw [EndFamily.restrict_app, EndFamily.restrict_app, cancel_epi] at w
    exact w
  · intro a
    obtain ⟨ρ, ⟨l, h⟩, -⟩ := p.existsUnique_first T a
    obtain ⟨r⟩ := q.exists_rows T ρ
    obtain ⟨b, w⟩ := (r.family q l).exists_lift
    have e : (φ b).slice g = ρ := by
      ext x
      change ((B).second ((U).obj x)).map g ≫ (φ b).app x n = _
      rw [EndFamily.restrict_app, w, Iso.inv_hom_id_assoc]
      exact r.recover x
    refine ⟨b, ?_⟩
    ext d
    rw [endValue_app, e, h]

end CatLib.FiniteBimoduleCategory
