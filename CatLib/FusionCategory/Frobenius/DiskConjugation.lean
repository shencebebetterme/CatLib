/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:05:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskModel

/-! # Transporting a disk motion back to the original ordering -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}


section
variable {w : Fin n → I} {z : Fin m → I}

def Order.pull (o : Order w z) : stabilizer z →* stabilizer w := by
  cases o with
  | braid z b h =>
    let φ := (MulAut.conj b⁻¹).toMonoidHom.comp (stabilizer z).subtype
    refine φ.codRestrict (stabilizer w) ?_
    intro g
    have hg : z ∘ endpointPerm n g.val = z := g.property
    change w ∘ endpointPerm n (b⁻¹ * g.val * b⁻¹⁻¹) = w
    rw [inv_inv,map_mul,map_mul]
    change ((w ∘ endpointPerm n b⁻¹) ∘ endpointPerm n g.val) ∘ endpointPerm n b = w
    rw [matching_inverse h,hg,h]

variable [Fintype I]
theorem Order.action (o : Order w z) (g : stabilizer z) :
    coloredMove F w (o.pull g) ≫ (o.iso F).hom =
      (o.iso F).hom ≫ coloredMove F z g := by
  cases o with
  | braid z b h =>
    rw [coloredMove_eq_block,coloredMove_eq_block]
    change block F w w (b⁻¹ * g.val * b⁻¹⁻¹) ≫ block F w z b =
      block F w z b ≫ block F z z g.val
    have he : w ∘ endpointPerm n (b⁻¹ * g.val * b⁻¹⁻¹) = w := ((Order.braid z b h).pull g).property
    rw [← block_mul F _ _ _ _ _ he,← block_mul F _ _ _ _ _ h,inv_inv,← mul_assoc,
      ← mul_assoc,mul_inv_cancel,one_mul]
end

def relabelBraid (w : Fin n → K) : stabilizer w →* stabilizer (τ ∘ w) :=
  (stabilizer w).subtype.codRestrict _ fun g =>
    show (τ ∘ w) ∘ endpointPerm n g.val = τ ∘ w from
      congrArg (τ ∘ ·) g.property

variable [Fintype I] [Fintype K] {w : Fin n → I}
    {l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))
local notation "Q" => modelColors F E τ
local notation "u₀" => joined a b d e

/-- The actual colored braid represented by a motion of the ordered lists. -/
def sendBraid : stabilizer u₀ →* stabilizer w := o.pull.comp (relabelBraid τ _)

theorem coordinates_action (g : stabilizer u₀)
    (s : fourSource Q a b d e ⟶ fourSource Q a b d e)
    (hs : (fourIso a b d e Q).hom ≫ coloredMove Q u₀ g = s ≫ (fourIso a b d e Q).hom)
    (x : 𝟙_ D ⟶ word F w) :
    coordinates F E τ a b d e o (x ≫ coloredMove F w (sendBraid τ a b d e o g)) =
      coordinates F E τ a b d e o x ≫ s := by
  have H (v : 𝟙_ D ⟶ word F w) :
      coordinates F E τ a b d e o v =
        modelSpace F E τ u₀ (v ≫ (o.iso F).hom) ≫ (fourIso a b d e Q).inv := by
    simp only [coordinates,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,
      Category.id_comp,Iso.symm_hom]
  rw [H,H,sendBraid,MonoidHom.comp_apply,Category.assoc,Order.action,
    ← Category.assoc, coloredMove_eq_block]
  have hm := model_action F E τ g.val (show u₀ ∘ endpointPerm _ g.val = u₀ from g.property)
    (x ≫ (o.iso F).hom)
  change modelSpace F E τ u₀ ((x ≫ (o.iso F).hom) ≫ block F _ _ g.val) ≫ _ = _
  rw [hm,← coloredMove_eq_block _ _ g]
  apply (cancel_mono (fourIso a b d e Q).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,← hs,Category.assoc,
    Iso.inv_hom_id_assoc]

end CatLib.Frobenius.Disk
