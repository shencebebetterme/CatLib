/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:36:15 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointTop
public import CatLib.Modular.WZW.MinusculeSummand

/-! # The outermost line in a product with the adjoint

Any submodule in the tensor product that reaches level k+2 contains
the pure tensor of the two highest vectors. This is a single line
because the two factors have unique highest lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {t : DynkinType} {k : ℕ} (a b : Weight t k)
local notation "X" => a.alcoveModule
local notation "Y" => b.alcoveModule
local notation "T" => WeightModule.tensor (X) (Y)
local notation "V" => a.integrableModule ⊗ b.integrableModule
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector

private theorem top_proj_tensor :
    (T).p.proj (a.degree + b.degree) =
      TensorProduct.map ((X).p.proj a.degree) ((Y).p.proj b.degree) := by
  let : Simple a.integrableModule.obj := inferInstanceAs (Simple a.alcoveModule)
  let : Simple b.integrableModule.obj := inferInstanceAs (Simple b.alcoveModule)
  have ha : ProbeTop a.integrableModule a.degree :=
    ProbeTop.simple a.alcoveVector_highest a.coord_factorial_ne_zero
  have hb : ProbeTop b.integrableModule b.degree :=
    ProbeTop.simple b.alcoveVector_highest b.coord_factorial_ne_zero
  apply (T).p.basis.ext
  rintro ⟨i,j⟩
  have e : (T).p.degree (i,j) = a.degree + b.degree ↔
      (X).p.degree i = a.degree ∧ (Y).p.degree j = b.degree := by
    change (X).p.degree i + (Y).p.degree j = _ ↔ _
    constructor
    · intro g
      have ht := congrArg t.height g
      rw [map_add,map_add] at ht
      have hi : t.height ((X).p.degree i) ≤ t.height a.degree := ha.le i
      have hj : t.height ((Y).p.degree j) ≤ t.height b.degree := hb.le j
      exact ⟨ha.2 i (show t.height a.degree ≤ t.height ((X).p.degree i) by omega),
        hb.2 j (show t.height b.degree ≤ t.height ((Y).p.degree j) by omega)⟩
    · exact fun ⟨u,v⟩ => congrArg₂ (· + ·) u v
  rw [WeightBasis.proj_basis,e]
  erw [Basis.tensorProduct_apply (X).p.basis (Y).p.basis i j]
  erw [TensorProduct.map_tmul,WeightBasis.proj_basis,WeightBasis.proj_basis]
  by_cases hi : (X).p.degree i = a.degree <;> by_cases hj : (Y).p.degree j = b.degree <;>
    simp [hi,hj]

theorem product_top_line (v : (T).obj.V) :
    ∃ r : ℂ, (T).p.proj (a.degree + b.degree) v = r • (z) := by
  rw [top_proj_tensor]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨r,hr⟩ := a.highest_line a.alcoveVector_highest x
    obtain ⟨s,hs⟩ := b.highest_line b.alcoveVector_highest y
    exact ⟨r*s, by erw [TensorProduct.map_tmul,hr,hs,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]⟩
  | add x y hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨r+s,by rw [map_add,hr,hs,add_smul]⟩

variable (hb : b.val = t.adjointLabel)
include hb

theorem adjoint_highest_outer (c : Weight t (k+2)) (hc : t.level c.val = k+2)
    {v : (T).obj.V} (hv : GradedHighest c.val (T) v) :
    c.degree = a.degree + b.degree := by
  obtain ⟨j,hj,_⟩ := a.highest_tensor_coeff hv
  change c.degree = a.degree + (Y).p.degree j at hj
  have n : ((k+2 : ℕ) : ℤ) = (t.level a.val : ℤ) + t.signedLevel ((Y).p.degree j) := by
    rw [← hc,← t.signedLevel_cast,← t.signedLevel_cast,← map_add]
    exact congrArg t.signedLevel hj
  have ha := a.property
  rw [hj,b.adjoint_top_degree hb j (by omega)]

theorem adjoint_tensor_bound : BoundedAbove (V) (k+2) := by
  have ha : BoundedAbove a.integrableModule k := a.levelBound
  have le : BoundedAbove b.integrableModule (t.level b.val) := b.integrable_level
  exact ha.tensor (le.mono (by rw [hb,t.level_adjointLabel]))

/-- Any subobject meeting the outer level contains the tensor highest vector. -/
theorem adjoint_outer_mono {U : t.TypeOneModules k} (g : U ⟶ (V)) [Mono g]
    (hu : ¬ BoundedAbove U (k+1)) :
    ∃ u : U.obj.obj.V, g.hom.val.hom.hom u = (z) := by
  let F := TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
  have inj : Function.Injective g.hom.val.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map g)).mp inferInstance
  obtain ⟨c,x,hc,hx⟩ := ((a.adjoint_tensor_bound b hb).of_mono g).highest_level hu
  have h : GradedHighest c.val (T) (g.hom.val.hom.hom x) :=
    hx.map g.hom (fun e => hx.ne_zero (inj (e.trans (map_zero _).symm)))
  obtain ⟨r,hr⟩ := a.product_top_line b (g.hom.val.hom.hom x)
  rw [← a.adjoint_highest_outer b hb c hc h] at hr
  have e := h.proj.symm.trans hr
  have ne : r ≠ 0 := fun er => h.ne_zero (by rw [e,er,zero_smul])
  exact ⟨r⁻¹ • x,by rw [map_smul,e,inv_smul_smul₀ ne]⟩

end CatLib.WZW.Weight
