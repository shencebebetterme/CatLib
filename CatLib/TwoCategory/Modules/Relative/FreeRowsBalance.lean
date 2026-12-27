/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:04:03 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.FreeRows

/-! # Balancing of the extended rows

Moving two middle objects in succession agrees with moving their
product, both for the balancing and for the two inner lineators.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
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
    {n : N.carrier} {F : M.endCat} {H : P.endCat} {G : N.endCat} {g : n ⟶ (N.eval n).obj G}
    (ρ : (M.endEmbedding.obj F).unmop.toFunctor ⋙ T.tensor.obj.first n ⟶
      T.tensor.obj.first n ⋙ (P.endEmbedding.obj H).unmop.toFunctor)

local notation "B" => T.tensor.obj
local notation "U" => (M.endEmbedding.obj F).unmop.toFunctor
local notation "V" => (P.endEmbedding.obj H).unmop.toFunctor
local notation "W" => (N.endEmbedding.obj G).unmop.toFunctor
local notation "J" => (P.endEmbedding.obj H).unmop.asRight
local notation "Z" => (N.endEmbedding.obj G).unmop.asRight
local notation "K" => T.outer.rightSlice

local notation "L" => (B).first n

private theorem balTensor (x : M.carrier) (d e : D) :
    ((B).balance (x ⊙ᵣ d) e n).hom ≫ ((B).balance x d (e ⊙ₗ n)).hom =
    (L).map (αᵣ x d e).inv ≫ ((B).balance x (d ⊗ e) n).hom ≫
      ((B).second x).map (αₗ d e n).hom := (B).balance_tensor x d e n

/-- Balancing the seed from x to x·d. -/
theorem rightSeed_shift (x : M.carrier) (d e : D) :
    ((B).first (e ⊙ₗ n)).map (μₗ (U) (mop d) x) ≫ (rightSeed T ρ (x ⊙ᵣ d)).app e ≫
      (V).map ((B).balance x d (e ⊙ₗ n)).hom =
    ((B).balance ((U).obj x) d (e ⊙ₗ n)).hom ≫ ((B).second ((U).obj x)).map (αₗ d e n).inv ≫
      (rightSeed T ρ x).app (d ⊗ e) ≫ (V).map (((B).second x).map (αₗ d e n).hom) := by
  let y := (U).obj x
  have comm :
      ((B).balance (y ⊙ᵣ d) e n).hom ≫ ((B).first (e ⊙ₗ n)).map (μₗ (U) (mop d) x) =
      (L).map (μₗ (U) (mop d) x ⊵ᵣ e) ≫ ((B).balance ((U).obj (x ⊙ᵣ d)) e n).hom :=
    (B).balance_first (μₗ (U) (mop d) x) e n
  have lin : μₗ (U) (mop d) x ⊵ᵣ e ≫ μₗ (U) (mop e) (x ⊙ᵣ d) ≫ (U).map (αᵣ x d e).inv =
      (αᵣ y d e).inv ≫ μₗ (U) (mop (d ⊗ e)) x :=
    μₗ_associativity_inv (U) (mop e) (mop d) x
  have nat : ρ.app ((x ⊙ᵣ d) ⊙ᵣ e) ≫ (V).map ((L).map (αᵣ x d e).inv) =
      (L).map ((U).map (αᵣ x d e).inv) ≫ ρ.app (x ⊙ᵣ (d ⊗ e)) :=
    (ρ.naturality (αᵣ x d e).inv).symm
  have sw : ((B).balance (y ⊙ᵣ d) e n).hom ≫ ((B).balance y d (e ⊙ₗ n)).hom ≫
      ((B).second y).map (αₗ d e n).inv =
    (L).map (αᵣ y d e).inv ≫ ((B).balance y (d ⊗ e) n).hom := by
    erw [← Category.assoc, balTensor, Category.assoc, Category.assoc,
      ← ((B).second y).map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  apply (cancel_epi ((B).balance (y ⊙ᵣ d) e n).hom).mp
  erw [← Category.assoc, comm, Category.assoc,
    ← Category.assoc _ ((rightSeed T ρ (x ⊙ᵣ d)).app e), rightSeed_balanced, Category.assoc,
    Category.assoc, ← (V).map_comp, balTensor, (V).map_comp, (V).map_comp, ← Category.assoc _ ((V).map ((L).map (αᵣ x d e).inv)),
    nat, Category.assoc, ← (L).map_comp_assoc, ← (L).map_comp_assoc]
  erw [Category.assoc, lin, (L).map_comp, Category.assoc, reassoc_of% sw,
    ← Category.assoc _ ((rightSeed T ρ x).app (d ⊗ e)), rightSeed_balanced]
  simp only [Category.assoc]

  rfl

namespace FreeRows
variable {T ρ} (r : FreeRows T ρ g)

/-- The row identities on translates extend to the middle balancing square. -/
theorem balance (h : IsFreeEnd G g) (x : M.carrier) (d : D) (y : N.carrier) :
    ((B).first ((W).obj y)).map (μₗ (U) (mop d) x) ≫ (r.row (x ⊙ᵣ d)).hom.app y ≫
      (V).map ((B).balance x d y).hom =
    ((B).balance ((U).obj x) d ((W).obj y)).hom ≫ ((B).second ((U).obj x)).map (μₗ (W) d y) ≫
      (r.row x).hom.app (d ⊙ₗ y) := by
  let A := N.translateLeft d
  let S := K ((U).obj x ⊙ᵣ d)
  let D' := (A.comp (K x)).comp (J)
  let a : (Z).comp S ⟶ D' :=
    ModuleFunctor.whiskerLeft (Z) (rightSliceMap T (μₗ (U) (mop d) x)) ≫
    r.row (x ⊙ᵣ d) ≫ ModuleFunctor.whiskerRight (rightSliceBalance T x d) (J)
  let b : (Z).comp S ⟶ D' :=
    ModuleFunctor.whiskerLeft (Z) (rightSliceBalance T ((U).obj x) d) ≫
    (ModuleFunctor.associator (Z) A _).inv ≫
    ModuleFunctor.whiskerRight (rightLinearLineator (N.endEmbedding.obj G).unmop d) (K ((U).obj x)) ≫
    (ModuleFunctor.associator A (Z) _).hom ≫ ModuleFunctor.whiskerLeft A (r.row x) ≫
    (ModuleFunctor.associator A (K x) (J)).inv
  have av (z : N.carrier) : a.hom.app z =
      ((B).first ((W).obj z)).map (μₗ (U) (mop d) x) ≫ (r.row (x ⊙ᵣ d)).hom.app z ≫
        (V).map ((B).balance x d z).hom := rfl
  have bv (z : N.carrier) : b.hom.app z =
      ((B).balance ((U).obj x) d ((W).obj z)).hom ≫ ((B).second ((U).obj x)).map (μₗ (W) d z) ≫
        (r.row x).hom.app (d ⊙ₗ z) := by
    change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  suffices a = b by rw [← av, ← bv, this]
  refine h.rightMap_ext S D' (T.tensor.property.2 _)
    (rightExactLinear_comp k P.carrier
      (rightExactLinear_comp k P.carrier (N.leftBy d) (T.tensor.property.2 x))
      (P.underlying_rightExact H)) a b ?_
  intro e
  let p (z : D) := z ⊴ₗ g ≫ μₗ (W) z n
  have eq : d ⊴ₗ p e ≫ μₗ (W) d (e ⊙ₗ n) =
      (αₗ d e n).inv ≫ p (d ⊗ e) ≫ (W).map (αₗ d e n).hom := by
    simp [p]
    erw [Iso.inv_hom_id_assoc]
  have comm :
      ((B).second ((U).obj x ⊙ᵣ d)).map (p e) ≫ ((B).first ((W).obj (e ⊙ₗ n))).map (μₗ (U) (mop d) x) =
      ((B).first (e ⊙ₗ n)).map (μₗ (U) (mop d) x) ≫ ((B).second ((U).obj (x ⊙ᵣ d))).map (p e) :=
    ((B).secondMap (μₗ (U) (mop d) x)).naturality (p e)
  have nat :
      ((B).second ((U).obj x)).map ((W).map (αₗ d e n).hom) ≫ (r.row x).hom.app (d ⊙ₗ e ⊙ₗ n) =
      (r.row x).hom.app ((d ⊗ e) ⊙ₗ n) ≫ (V).map (((B).second x).map (αₗ d e n).hom) :=
    (r.row x).hom.naturality (αₗ d e n).hom
  have bal :
      ((B).second ((U).obj x ⊙ᵣ d)).map (p e) ≫ ((B).balance ((U).obj x) d ((W).obj (e ⊙ₗ n))).hom =
      ((B).balance ((U).obj x) d (e ⊙ₗ n)).hom ≫ ((B).second ((U).obj x)).map (d ⊴ₗ p e) :=
    (B).balance_second ((U).obj x) d (p e)
  change ((B).second ((U).obj x ⊙ᵣ d)).map (p e) ≫ a.hom.app _ =
    ((B).second ((U).obj x ⊙ᵣ d)).map (p e) ≫ b.hom.app _
  erw [av, bv, ← Category.assoc, comm, Category.assoc,
    ← Category.assoc _ ((r.row (x ⊙ᵣ d)).hom.app _), r.value (x ⊙ᵣ d) e,
    ← Category.assoc _ ((B).balance ((U).obj x) d ((W).obj (e ⊙ₗ n))).hom, bal,
    Category.assoc ((B).balance ((U).obj x) d (e ⊙ₗ n)).hom,
    ← ((B).second ((U).obj x)).map_comp_assoc, eq,
    ((B).second ((U).obj x)).map_comp_assoc, ((B).second ((U).obj x)).map_comp_assoc,
    nat, ← Category.assoc _ ((r.row x).hom.app _), r.value x (d ⊗ e)]
  exact rightSeed_shift T ρ x d e

end FreeRows
end CatLib.FiniteBimoduleCategory
