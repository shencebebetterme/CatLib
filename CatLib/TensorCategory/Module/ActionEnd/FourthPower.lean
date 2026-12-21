/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:19:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.FourierUnit
public import CatLib.TensorCategory.Module.ActionEnd.HochschildAction

/-! # Normalization and the fourth power of the modular Fourier transform -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

local notation "R" => reverseBraiding C
local notation "qr" => @Q k _ C _ _ R
local notation "pr" => @insert k _ C _ _ R
local notation "tr" => @test C _ _ R

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "t⁻" => Iso.inv (twistOperator k C r)
local notation "θ" => r.θ.hom.app
local notation "m" => multiply k C
local notation "g" => turn k C

variable {k C} {l : obj k C ⟶ 𝟙_ C}
local notation "s" => fourier k C l
local notation "sr" => @fourier k _ C _ _ R l

variable {x : kˣ}

theorem normalization_factor [IsIso s] (h : sr ≫ s = (x : k) • 𝟙 _) :
    Q k C ≫ (l ⊗ₘ l) ≫ (λ_ _).hom = (x : k) • 𝟙 _ := by
  have e : s ≫ sr = (x : k) • 𝟙 _ := by
    apply (cancel_mono s).mp
    rw [assoc,h,Linear.comp_smul,comp_id,Linear.smul_comp,id_comp]
  have f := congrArg (fun w => unit k C ≫ w ≫ augment k C) e
  change unit k C ≫ (s ≫ sr) ≫ augment k C = unit k C ≫ ((x : k) • 𝟙 A) ≫ augment k C at f
  rw [assoc,@fourier_aug k _ C _ _ R,Linear.smul_comp,id_comp,Linear.comp_smul,unit_aug,
    ← assoc,unit_fourier,assoc,assoc,← leftUnitor_naturality,← assoc (l ▷ A),← MonoidalCategory.tensorHom_def] at f
  exact f

theorem fourth_factor (hh : PerfectEvaluation (m ≫ l)) (h : sr ≫ s = (x : k) • 𝟙 _) :
    s ≫ s ≫ s ≫ s = ((x : k)^2) • r.θ.inv.app A := by
  obtain ⟨z,e⟩ := turn_adjoint hh
  rw [reverse_fourier e,assoc] at h
  apply (cancel_epi (θ A)).mp
  rw [Linear.comp_smul,Iso.hom_inv_id_app,← turn_adjoint_square r hh e,assoc,← assoc z s,
    ← assoc (z ≫ s),assoc z s,h,Linear.smul_comp,id_comp,Linear.comp_smul,h,pow_two,mul_smul]
  rfl

omit [BraidedCategory C] in
theorem invariant_scale (h : Invariant k C l) (y : k) : Invariant k C (y • l) := by
  intro X
  simp only [MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul,h X]

theorem fourier_scale (y : k) :
    fourier k C (y • l) = y • fourier k C l := by
  simp only [fourier,MonoidalLinear.smul_whiskerRight,Linear.comp_smul,Linear.smul_comp]

theorem normalize (h : Invariant k C l) (hh : PerfectEvaluation (m ≫ l)) [IsIso s]
    [IsAlgClosed k] :
    ∃ y : k, Invariant k C (y • l) ∧ normalized k C (y • l) ∧ ModularRelations k C r (y • l) := by
  obtain ⟨d,hd⟩ := fourier_product r h hh
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (d : k)⁻¹ (by decide : 0 < 2)
  have j : y * y * (d : k) = 1 := by rw [← pow_two,hy,inv_mul_cancel₀ d.ne_zero]
  have ny := invariant_scale h y
  refine ⟨y,ny,?_,?_⟩
  · unfold normalized
    rw [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.smul_comp,Linear.comp_smul]
    rw [← MonoidalCategory.tensorHom_def,normalization_factor hd,← mul_smul,← mul_smul,j,one_smul]
  have hy0 : y ≠ 0 := by intro w; simp [w] at j
  let : IsIso (fourier k C (y • l)) := by
    rw [fourier_scale]
    exact ⟨y⁻¹ • inv s,by simp [Linear.smul_comp,Linear.comp_smul,← mul_smul,hy0]⟩
  refine ⟨modular_cube r ny,?_⟩
  simp only [fourier_scale,Linear.comp_smul,Linear.smul_comp,fourth_factor r hh hd,← mul_smul]
  rw [show y * y * y * (y * (d : k)^2) = 1 by
    calc
      _ = (y * y * (d : k))^2 := by ring
      _ = 1 := by rw [j,one_pow],one_smul]

variable [IsAlgClosed k]

theorem modular_relations (nd : Nondegenerate k C) :
    ∃ f, Invariant k C f ∧ normalized k C f ∧ ModularRelations k C r f := by
  obtain ⟨f,h,hh⟩ := exists_invariant nd
  let := fourier_iso nd hh
  obtain ⟨y,w⟩ := normalize r h hh
  exact ⟨y • f,w⟩

end CatLib.AdjointEnd
