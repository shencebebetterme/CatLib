/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:26:44 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairRows
public import CatLib.FusionCategory.Witt.ProductRibbon

/-! # The branching weights 8, 4, 8, 4 -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight.IsingExtension
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y Z : Witt.Model ℂ} {a b c d : ℂ}
    (x : IsingExtension X a b) (y : IsingExtension Y c d) (p : Witt.Product X Y Z)

theorem disjoint : Module.finrank ℂ (x.K ⟶ x.F.f.obj.A) = 0 := by
  by_contra ne
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero ne)
  have e := x.r.θ.hom.naturality f
  change f ≫ x.r.θ.hom.app _ = x.r.θ.hom.app x.K ≫ f at e
  erw [x.twistK,x.twistF,Preadditive.comp_neg,Category.comp_id,Category.id_comp] at e
  exact (by norm_num : (-1 : ℂ) ≠ 1) (smul_left_injective ℂ hf (by simpa using e))

theorem biprod_norm {S T : Z.C} (hs : Module.finrank ℂ (S ⟶ S) = 4)
    (ht : Module.finrank ℂ (T ⟶ T) = 4) (h : Module.finrank ℂ (S ⟶ T) = 0) :
    Module.finrank ℂ (S ⊞ T ⟶ S ⊞ T) = 8 := by
  let := SimpleClass.fintype ℂ Z.C
  rw [(NegativeFiber.biprodEquiv _ _ _).finrank_eq, Module.finrank_prod,
    hom_finrank_symmetric ℂ _ S, hom_finrank_symmetric ℂ _ T,
    (NegativeFiber.biprodEquiv S _ _).finrank_eq, (NegativeFiber.biprodEquiv T _ _).finrank_eq,
    Module.finrank_prod, Module.finrank_prod, hom_finrank_symmetric ℂ T S, hs, ht, h]

theorem weights (i : Fin 4) :
    Module.finrank ℂ (table x y p i ⟶ table x y p i) = if i = 0 ∨ i = 2 then 8 else 4 := by
  have spin : Module.finrank ℂ (paired p x.F.s.obj.A y.F.s.obj.A ⟶
      paired p x.F.s.obj.A y.F.s.obj.A) = 4 := by
    rw [paired, p.hom_finrank, x.normS, y.normS]
  fin_cases i
  · refine biprod_norm (Z := Z) (S := paired p x.K y.K)
      (T := paired p x.F.f.obj.A y.F.f.obj.A) ?_ ?_ ?_
    · rw [paired,p.hom_finrank,x.normK,y.normK]
    · rw [paired,p.hom_finrank,x.normF,y.normF]
    · rw [paired,paired,p.hom_finrank,x.disjoint,zero_mul]
  · exact spin
  · refine biprod_norm (Z := Z) (S := paired p x.F.f.obj.A y.K)
      (T := paired p x.K y.F.f.obj.A) ?_ ?_ ?_
    · rw [paired,p.hom_finrank,x.normF,y.normK]
    · rw [paired,p.hom_finrank,x.normK,y.normF]
    · rw [paired,paired,p.hom_finrank,y.disjoint,mul_zero]
  · exact spin

def ambientTwist (z : ℂ) : Fin 4 → ℂ := ![1,z,-1,z]

theorem twists (i : Fin 4) :
    (p.ribbon x.r y.r).θ.hom.app (table x y p i) =
      ambientTwist (a*c) i • 𝟙 (table x y p i) := by
  have uk : x.r.θ.hom.app x.K = (1 : ℂ) • 𝟙 x.K := by rw [one_smul, x.twistK]; rfl
  have vk : y.r.θ.hom.app y.K = (1 : ℂ) • 𝟙 y.K := by rw [one_smul, y.twistK]; rfl
  have uf : x.r.θ.hom.app x.F.f.obj.A = (-1 : ℂ) • 𝟙 x.F.f.obj.A := by
    rw [neg_one_smul, x.twistF]; rfl
  have vf : y.r.θ.hom.app y.F.f.obj.A = (-1 : ℂ) • 𝟙 y.F.f.obj.A := by
    rw [neg_one_smul, y.twistF]; rfl
  have h₀ := p.ribbon_pair_scalar x.r y.r uk vk
  have h₁ := p.ribbon_pair_scalar x.r y.r uf vf
  have h₂ := p.ribbon_pair_scalar x.r y.r uf vk
  have h₃ := p.ribbon_pair_scalar x.r y.r uk vf
  have hs := p.ribbon_pair_scalar x.r y.r x.twistS y.twistS
  rw [one_mul] at h₀ h₃
  rw [mul_one] at h₂
  rw [neg_mul_neg, one_mul] at h₁
  fin_cases i
  · exact twist_biprod h₀ h₁
  · exact hs
  · exact twist_biprod h₂ h₃
  · exact hs

end CatLib.ModularHeight.IsingExtension
