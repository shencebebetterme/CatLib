/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:53:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalOrbitMass
public import CatLib.FusionCategory.Frobenius.LocalTraceDivisibility
public import CatLib.FusionCategory.Frobenius.LocalBlockDimensions

/-! # The FP mass of a restricted rectangular block

Each term is indexed by a simple K of the ambient block and is present
precisely if KJ* belongs to E. This criterion commutes with duality when
E is the least permissible subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


open BlockMorita LocalBlock
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion LocalBlock.action diagonalPreadditive
  ClosedSimpleClasses.fusionCategory
variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))

variable [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
  (J : Block u v) [Simple J]

theorem translate_iff (mem : E.property (homObj J J)) (K : Block u v) :
    (∃ X : E.Category, Nonempty (Retract K (X.obj ⊙ₗ J))) ↔ E.property (homObj J K) := by
  let := LocalBlock.simple_underlying u v J
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J.obj).some
  have criterion := LocalTrace.orbit_iff J.property K.property.2 (HasRightDual.exact (X := J.obj))
    (reversePairing s) (LocalTrace.underlying_end E J.property mem)
  constructor
  · rintro ⟨X,⟨r⟩⟩
    obtain ⟨_,h⟩ := criterion.mp ⟨X.obj.obj, ⟨X.obj.property,X.property⟩, ⟨r.map (block u v).ι⟩⟩
    exact h
  · intro h
    obtain ⟨W,⟨b,w⟩,⟨r⟩⟩ := criterion.mpr ⟨(homObj J K).property,h⟩
    exact ⟨⟨⟨W,b⟩,w⟩,⟨(block u v).homMk r.i,(block u v).homMk r.r,
      (block u v).hom_ext r.retract⟩⟩

theorem fpDim_block_sum [Fintype (SimpleClass (Block u v))] (mem : E.property (homObj J J)) :
    E.fpDim = ∑ i : SimpleClass (Block u v),
      if E.property (homObj J i.rep) then fusionFPDim ℂ (homObj i.rep i.rep) else 0 := by
  let := LocalBlock.finite u v
  let := LocalBlock.linear u v
  let : Nonempty (SimpleClass (Block u v)) := ⟨SimpleClass.of J⟩
  have irr := block_ind u v
  have ss := LocalBlock.semisimple u v
  obtain ⟨d,⟨hd,n⟩,_⟩ := existsUnique_moduleFPDimension ℂ irr ss
  refine (fpDim_orbit E hd irr ss n J (LocalBlock.internalHom J J) mem).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact if_congr (translate_iff u v E J mem i.rep) (block_fpDim u v hd n i.rep).symm rfl

def homObj_iso {K L : Block u v} (e : K ≅ L) :
    homObj J K ≅ homObj J L :=
  (block u u).isoMk (whiskerRightIso ((block u v).ι.mapIso e) _)

def end_iso {K L : Block u v} (e : K ≅ L) :
    homObj K K ≅ homObj L L :=
  let i := (block u v).ι.mapIso e
  (block u u).isoMk (i ⊗ᵢ (dualIso i).symm)

end CatLib.Frobenius.Local
