/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:38:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedComparison

/-!
# From component equivalences to comparisons of homogeneous systems

Only the associator square is needed. Essential surjectivity supplies
the unit comparison, and a regular marking square identifies the two
neutral embeddings by a monoidal natural isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits FiniteSemisimpleBimoduleCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] [e.Linear k]
    (P : PicardMultiplication k G A) (Q : PicardMultiplication k G B)

variable {e P Q} [IsAlgClosed k]

/-- The homogeneous category with its neutral unit and unscaled reassociation. -/
abbrev CoherentReassociation.pieces (a : P.CoherentReassociation) :=
  (((P.presentation a.val).rescale a.identityCorrection.val).extensionData
    (a.property.1.neutralTensor a.identityCorrection)).Corrected a.identityCorrection.afterRescale

namespace ProductMap
variable (j : P.ProductMap Q) (a : P.CoherentReassociation) (b : Q.CoherentReassociation)
    [∀ g, (j.F g).IsEquivalence]

def piecesFunctor : a.pieces ⥤ b.pieces := j.total

instance : (j.piecesFunctor a b).Additive := inferInstanceAs j.total.Additive
instance : (j.piecesFunctor a b).Linear k := inferInstanceAs (j.total.Linear k)
instance : (j.piecesFunctor a b).IsEquivalence := j.total_isEquivalence inferInstance

local notation "F" => j.piecesFunctor a b

/-- Recover the unit isomorphism from the preimage of the target unit. -/
def piecesUnit : 𝟙_ b.pieces ≅ (F).obj (𝟙_ a.pieces) := by
  let X := (F).objPreimage (𝟙_ b.pieces)
  let i := (F).objObjPreimageIso (𝟙_ b.pieces)
  let Y := (F).obj (𝟙_ a.pieces)
  let m : (F).obj (𝟙_ a.pieces ⊗ X) ≅ Y ⊗ (F).obj X := j.tensorator _ _
  exact i.symm ≪≫ ((F).mapIso (λ_ X)).symm ≪≫ m ≪≫ whiskerLeftIso Y i ≪≫ ρ_ Y

variable {a b}

/-- A comparison of reassociations is monoidal on the corrected homogeneous categories. -/
@[instance_reducible] def piecesMonoidal (w : j.Intertwines a.val b.val) :
    (j.piecesFunctor a b).Monoidal := by
  let μ (X Y : a.pieces) : (j.piecesFunctor a b).obj X ⊗ (j.piecesFunctor a b).obj Y ≅
      (j.piecesFunctor a b).obj (X ⊗ Y) := (j.tensorator X Y).symm
  refine (coreMonoidalOfAssociativity (j.piecesFunctor a b) (j.piecesUnit a b) μ
    (fun f g => (j.comparison _ _ w).natural f g) ?_).toMonoidal
  intro X Y Z
  let L := (P.comparisons a.val).reassociation
  let R := (Q.comparisons b.val).reassociation
  let θ := j.comparison _ _ w
  change R.right (θ.μ X Y).hom (j.total.obj Z) ≫ (θ.μ (L.tensor X Y) Z).hom ≫
      j.total.map ((1 : kˣ) • (1 : kˣ) • L.α X Y Z) =
    ((1 : kˣ) • (1 : kˣ) • R.α (j.total.obj X) (j.total.obj Y) (j.total.obj Z)) ≫
      R.left (j.total.obj X) (θ.μ Y Z).hom ≫ (θ.μ X (L.tensor Y Z)).hom
  rw [one_smul,one_smul,one_smul,one_smul]
  exact θ.assoc X Y Z


def piecesComparison (w : j.Intertwines a.val b.val) :
    (a.property.1.system a.identityCorrection).Comparison (b.property.1.system b.identityCorrection) where
  equiv := (j.piecesFunctor a b).asEquivalence
  monoidal := j.piecesMonoidal w
  additive := inferInstanceAs (j.piecesFunctor a b).Additive
  linear := inferInstanceAs ((j.piecesFunctor a b).Linear k)
  degree _ := rfl

end ProductMap

namespace Rebase
variable (j : Rebase e P Q)
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}

instance (g : G) : (j.map.F g).IsEquivalence :=
  inferInstanceAs (j.J g).toEquivalence.functor.IsEquivalence

/-- Over a regular comparison at degree one the piecewise equivalence respects the marking. -/
theorem marked (reg : j.IsMarked) (w : j.map.Intertwines a.val b.val) :
    ∃ i : a.property.1.neutralFunctor a.identityCorrection ⋙
        (j.map.piecesComparison w).equiv.functor ≅ e ⋙ b.property.1.neutralFunctor b.identityCorrection,
      i.hom.IsMonoidal := by
  obtain ⟨i,hi⟩ := j.preserves_neutral a b reg w
  refine ⟨i,isMonoidal_of_tensor _ fun X Y => ?_⟩
  rw [Functor.LaxMonoidal.comp_μ,Category.assoc]
  exact hi X Y

end Rebase
end CatLib.PicardMultiplication
