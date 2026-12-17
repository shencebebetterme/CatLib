/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:52:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockOpposite
public import CatLib.FusionCategory.Frobenius.LocalChainPowers

/-! # Conjugation exchanges the two local generators

For a rectangular object J, the functor W ↦ J* (W J) takes powers
of JJ* in the first diagonal to powers of J*J in the second. Every
object of the generated subcategory is a finite sum of retracts of
such powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory Limits BlockMorita FusionCenter
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts blockFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Simple U] [Simple V] (J : Block u v)

/-- Transport from the first diagonal to the second by J. -/
def conjugate : Block u u ⥤ Block v v :=
  (block v v).lift ((block u u).ι ⋙ tensorRight J.obj ⋙ tensorLeft (J.objᘁ : A))
    (fun W => tensor_mem_block v v (opposite J).property.1
      (columnClosed v W.obj J.obj J.property.2))

instance : (conjugate J).Additive where
  map_add := by
    intro W T f g
    apply (block v v).hom_ext
    change J.objᘁ ◁ ((f.hom + g.hom) ▷ J.obj) = _ + _
    rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add]
    rfl

/-- Replace the double dual of J in the end object by J itself. -/
def oppositeEndIso :
    (homObj (opposite J) (opposite J)).obj ≅ (J.objᘁ : A) ⊗ J.obj :=
  whiskerLeftIso (J.objᘁ : A) ((block u v).ι.mapIso (oppositeOpposite J))

def conjugateUnit : (conjugate J).obj (𝟙_ (Block u u)) ≅ homObj (opposite J) (opposite J) :=
  (block v v).isoMk (whiskerLeftIso (J.objᘁ : A) (rowIso u v J) ≪≫ (oppositeEndIso J).symm)

def conjugateStep (W : Block u u) :
    (conjugate J).obj (homObj J J ⊗ W) ≅
      homObj (opposite J) (opposite J) ⊗ (conjugate J).obj W :=
  (block v v).isoMk
    (whiskerLeftIso (J.objᘁ : A)
      ((α_ (J.obj ⊗ J.objᘁ) W.obj J.obj) ≪≫ (α_ J.obj (J.objᘁ : A) (W.obj ⊗ J.obj))) ≪≫
      (α_ (J.objᘁ : A) J.obj ((J.objᘁ : A) ⊗ W.obj ⊗ J.obj)).symm ≪≫
      whiskerRightIso (oppositeEndIso J).symm _)

/-- Each extra copy of JJ* adds one copy of J*J. The base case has
one extra copy from the two outer factors of the conjugation. -/
def conjugatePower (n : ℕ) :
    (conjugate J).obj (tensorPowerObject (homObj J J) n) ≅
      tensorPowerObject (homObj (opposite J) (opposite J)) (n+1) := by
  induction n with
  | zero => exact conjugateUnit J ≪≫ (ρ_ _).symm
  | succ n ih => exact conjugateStep J _ ≪≫ whiskerLeftIso _ ih

theorem conjugate_generated {W : Block u u} (h : LocalChain.generated (homObj J J) W) :
    LocalChain.generated (homObj (opposite J) (opposite J)) ((conjugate J).obj W) := by
  let T := homObj (opposite J) (opposite J)
  have ht := LocalChain.generated_tensor T
  obtain ⟨n, Z, simple, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) W
  refine ht.of_iso ((conjugate J).mapIso e ≪≫ (conjugate J).mapBiproduct Z).symm
    (ht.sum _ (fun i => ?_))
  let := simple i
  obtain ⟨m, ⟨r⟩⟩ := LocalChain.exists_power
    ((LocalChain.generated_tensor _).of_mono (biproduct.ι Z i ≫ e.inv) h)
  exact LocalChain.of_retract ht ((r.map (conjugate J)).trans (Retract.ofIso (conjugatePower J m)))
    (LocalChain.power_mem ht (LocalChain.mem_generated T) _)

end CatLib.Frobenius.LocalBlock
