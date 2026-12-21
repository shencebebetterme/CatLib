/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:19:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Pure

/-! # Cotensoring the doubled differential with the trivial integral comodule -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Primitive
open CategoryTheory MonoidalCategory Category Limits BraidedCategory
open ModuleCat.MonoidalCategory LaxCentralCoalgebra
open scoped ComonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def detect : M.A ⊗ K ⊗ N.A ⟶ K :=
  K ◁ ((ρ_ K).hom ≫ ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)) ≫ (ρ_ K).hom

theorem read (m : K) : detect (m ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] (1 : ℤ))) = m := by
  have t (y : K) : (ρ_ K).hom (y ⊗ₜ[ℤ] (1 : ℤ)) = y :=
    ConcreteCategory.congr_hom (ρ_ K).inv_hom_id y
  change (ρ_ K).hom (m ⊗ₜ[ℤ] ((ρ_ K).hom (x ⊗ₜ[ℤ] (1 : ℤ))).2) = m
  rw [t]
  exact t m

theorem balanced_iff (z : M.A ⊗ N.A) :
    structureMap.first M N z = second M N z ↔ ((ρ_ K).hom z).2 = 0 := by
  suffices w : ∀ m : K, structureMap.first M N (m ⊗ₜ[ℤ] (1 : ℤ)) =
      second M N (m ⊗ₜ[ℤ] (1 : ℤ)) ↔ m.2 = 0 by
    have h := w ((ρ_ K).hom z)
    have t : (ρ_ K).hom z ⊗ₜ[ℤ] (1 : ℤ) = z :=
      ConcreteCategory.congr_hom (ρ_ K).hom_inv_id z
    rw [t] at h
    exact h
  intro m
  refine (test_M (B := N) (isTrivial _) m (1 : ℤ)).trans ?_
  constructor
  · intro h
    have k := congrArg (fun v => detect v) h
    change detect (twice m ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] (1 : ℤ))) = detect 0 at k
    rw [read,map_zero,twice_apply] at k
    exact (mul_eq_zero.mp (congrArg Prod.fst k : 2 * m.2 = 0)).resolve_left (by decide)
  · intro h
    have t : twice m = 0 := by rw [twice_apply,h,mul_zero]; rfl
    rw [t,TensorProduct.zero_tmul]

def embed : N.A ⟶ M.A ⊗ N.A := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ≫ (ρ_ K).inv
def extract : M.A ⊗ N.A ⟶ N.A := (ρ_ K).hom ≫ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

theorem embed_balanced : embed ≫ structureMap.first M N = embed ≫ second M N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  apply (balanced_iff (embed n)).mpr
  have t : (ρ_ K).hom (embed n) = ((n,0) : ℤ × ℤ) :=
    ConcreteCategory.congr_hom (ρ_ K).inv_hom_id (n,0)
  rw [t]

theorem inverse_embed : embed ≫ extract = 𝟙 _ := by
  unfold embed extract
  erw [assoc,Iso.inv_hom_id_assoc]
  rfl

def kernelIso (p : structureMap.Product M N) : p.obj.A ≅ N.A where
  hom := p.incl ≫ extract
  inv := p.lift embed embed_balanced
  inv_hom_id := by rw [p.fac_assoc,inverse_embed]
  hom_inv_id := by
    rw [← cancel_mono p.incl,assoc,p.fac,id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    have h := (balanced_iff (p.incl y)).mp (ConcreteCategory.congr_hom p.condition y)
    let m := (ρ_ K).hom (p.incl y)
    change (ρ_ K).inv ((m.1,0) : ℤ × ℤ) = p.incl y
    rw [show ((m.1,0) : ℤ × ℤ) = m from Prod.ext rfl h.symm]
    exact ConcreteCategory.congr_hom (ρ_ K).hom_inv_id (p.incl y)

end CatLib.Bimonad.Primitive
