/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:08:33 +08:00
-/
module

public import CatLib.Modular.WZW.ProductTop
public import CatLib.HopfAlgebra.Quantum.ShortWeights
public import CatLib.Modular.WZW.AlcoveSummand
public import CatLib.Modular.WZW.DiagonalCoefficient

/-! # Preservation of highest tensors under translation

Prepend the top vector of a third module and project the first two
factors onto their Cartan product. The leading right coefficient is
preserved up to a nonzero scalar. Consequently every occurring shift
continues to occur as the left label increases inside the alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {t : DynkinType} {k : ℕ} (a b c d : Weight t k)

/-- A left coordinate detecting the chosen top vector. -/
def topIndex : a.alcoveModule.Index := Classical.choose (show
    ∃ i, a.alcoveModule.p.basis.repr a.alcoveVector i ≠ 0 from by
      by_contra! h
      exact a.alcoveVector_highest.ne_zero (a.alcoveModule.p.basis.repr.injective (by ext i; simp [h])))

theorem topIndex_ne : a.alcoveModule.p.basis.repr a.alcoveVector a.topIndex ≠ 0 :=
  Classical.choose_spec (p := fun i => a.alcoveModule.p.basis.repr a.alcoveVector i ≠ 0) _

theorem topIndex_degree : a.alcoveModule.p.degree a.topIndex = a.degree :=
  a.alcoveVector_highest.support _ a.topIndex_ne

def topCoeff : a.alcoveModule.obj.V →ₗ[ℂ] ℂ :=
  (a.alcoveModule.p.basis.repr a.alcoveVector a.topIndex)⁻¹ •
    a.alcoveModule.p.basis.coord a.topIndex

theorem topCoeff_proj (x : a.alcoveModule.obj.V) :
    a.alcoveModule.p.proj a.degree x = a.topCoeff x • a.alcoveVector := by
  obtain ⟨s,e⟩ := a.highest_line a.alcoveVector_highest x
  have h := congrArg (fun y => a.alcoveModule.p.basis.repr y a.topIndex) e
  rw [WeightBasis.proj_repr,ite_eq_left a.topIndex_degree,map_smul,Finsupp.smul_apply,
    smul_eq_mul] at h
  rw [e]
  congr 1
  change s = _⁻¹ * a.alcoveModule.p.basis.repr x a.topIndex
  rw [h,mul_left_comm,inv_mul_cancel₀ a.topIndex_ne,mul_one]

/-- The coefficient of the top line on the left. -/
def topSlice (Y : t.WeightModules k) :
    (a.alcoveModule.tensor Y).obj.V →ₗ[ℂ] Y.obj.V :=
  (a.alcoveModule.p.basis.repr a.alcoveVector a.topIndex)⁻¹ •
    leftCoeff a.alcoveModule Y a.topIndex

theorem topSlice_tmul (Y : t.WeightModules k) (x : a.alcoveModule.obj.V) (y : Y.obj.V) :
    a.topSlice Y (x ⊗ₜ[ℂ] y) = a.topCoeff x • y := by
  rw [topSlice,LinearMap.smul_apply,leftCoeff_tmul,smul_smul]
  rfl

theorem topSlice_ne {Y : t.WeightModules k} {m : Fin t.rank → ℕ}
    {v : (a.alcoveModule.tensor Y).obj.V}
    (hv : GradedHighest m (a.alcoveModule.tensor Y) v) : a.topSlice Y v ≠ 0 := by
  obtain ⟨j,_,z,hz,e⟩ := a.highest_tensor_coeff hv
  rw [topSlice,LinearMap.smul_apply]
  apply smul_ne_zero (inv_ne_zero a.topIndex_ne)
  intro he
  have h := leftCoeff_repr a.alcoveModule Y a.topIndex v j
  rw [he,map_zero,Finsupp.zero_apply,e,map_smul,Finsupp.smul_apply,smul_eq_mul] at h
  exact mul_ne_zero hz a.topIndex_ne h.symm

theorem exists_add_left (hle : b.val ≤ a.val) : ∃ d : Weight t k, d.val + b.val = a.val := by
  let x := a.val - b.val
  have eq : x + b.val = a.val := funext fun i => Nat.sub_add_cancel (hle i)
  have hx := a.property
  rw [← eq,t.level_add] at hx
  exact ⟨⟨x,(Nat.le_add_right _ _).trans hx⟩,eq⟩

variable {a b d}
local notation "A" => a.alcoveModule
local notation "B" => b.alcoveModule
local notation "D" => d.alcoveModule
local notation "Retr" => Retract a.integrableModule (d.integrableModule ⊗ b.integrableModule)
local notation "z" => d.alcoveVector ⊗ₜ[ℂ] b.alcoveVector

theorem sum_top (he : d.val + b.val = a.val) (r : Retr) :
    ∃ s : ℂ, s ≠ 0 ∧ r.i.hom.val.hom.hom a.alcoveVector = s • (z) ∧
      r.r.hom.val.hom.hom (s • (z)) = a.alcoveVector := by
  have hd : d.degree + b.degree = a.degree := by ext j; simp [degree,← he]
  obtain ⟨s,e⟩ := d.product_top_line b (r.i.hom.val.hom.hom a.alcoveVector)
  rw [hd] at e
  have hi : r.i.hom.val.hom.hom a.alcoveVector = s • (z) :=
    (proj_map r.i a.degree a.alcoveVector |>.trans
      (congrArg r.i.hom.val.hom.hom a.alcoveVector_highest.proj)).symm.trans e
  have hr : r.r.hom.val.hom.hom (s • (z)) = a.alcoveVector := by
    rw [← hi]
    exact congrArg (fun f : a.integrableModule ⟶ a.integrableModule =>
      f.hom.val.hom.hom a.alcoveVector) r.retract
  exact ⟨s,fun h => a.alcoveVector_highest.ne_zero (by rw [h,zero_smul,map_zero] at hr; exact hr.symm),
    hi,hr⟩

/-- Project the first two factors onto their highest summand. -/
def prependTop (r : Retr) (Y : t.WeightModules k) :
    (D) ⊗ ((B) ⊗ Y) ⟶ (A) ⊗ Y :=
  (α_ (D) (B) Y).inv ≫ r.r.hom ▷ Y

theorem prependTop_tmul (r : Retr) (Y : t.WeightModules k)
    (v : (D).obj.V) (x : (B).obj.V) (y : Y.obj.V) :
    (prependTop r Y).val.hom.hom (v ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) =
      r.r.hom.val.hom.hom (v ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y := by
  change TensorProduct.map r.r.hom.val.hom.hom (LinearMap.id (R := ℂ) (M := Y.obj.V))
    ((TensorProduct.assoc ℂ (D).obj.V (B).obj.V Y.obj.V).symm (v ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y))) = _
  rw [TensorProduct.assoc_symm_tmul,TensorProduct.map_tmul,LinearMap.id_apply]

theorem topSlice_prependTop (he : d.val + b.val = a.val) (r : Retr)
    {s : ℂ} (hs : r.r.hom.val.hom.hom (s • (z)) = a.alcoveVector)
    (Y : t.WeightModules k) (v : (b.alcoveModule.tensor Y).obj.V) :
    s • a.topSlice Y ((prependTop r Y).val.hom.hom (d.alcoveVector ⊗ₜ[ℂ] v)) = b.topSlice Y v := by
  have hd : d.degree + b.degree = a.degree := by ext j; simp [degree,← he]
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,smul_add,hx,hy]
  | tmul x y =>
    rw [prependTop_tmul,topSlice_tmul,topSlice_tmul,smul_smul]
    congr 1
    apply (smul_left_injective ℂ a.alcoveVector_highest.ne_zero)
    dsimp only
    rw [mul_smul,← topCoeff_proj]
    have h : ((D).tensor (B)).p.proj (d.degree + b.degree) (d.alcoveVector ⊗ₜ[ℂ] x) =
        d.alcoveVector ⊗ₜ[ℂ] (B).p.proj b.degree x := by
      let F := TensorProduct.mk ℂ (D).obj.V (B).obj.V d.alcoveVector
      suffices ((D).tensor (B)).p.proj (d.degree + b.degree) ∘ₗ F =
          F ∘ₗ (B).p.proj b.degree from LinearMap.congr_fun this x
      apply (B).p.basis.ext
      intro m
      change ((D).tensor (B)).p.proj _ (d.alcoveVector ⊗ₜ[ℂ] (B).p.basis m) =
        d.alcoveVector ⊗ₜ[ℂ] (B).p.proj b.degree ((B).p.basis m)
      · have hq := WeightModule.proj_tmul (D) (B) d.alcoveVector_highest.proj
          (show (B).p.proj ((B).p.degree m) ((B).p.basis m) = (B).p.basis m by simp)
        rw [WeightBasis.proj_basis]
        split
        · rename_i e
          rw [← e]
          exact hq
        · rename_i e
          rw [TensorProduct.tmul_zero]
          have hp := ((D).tensor (B)).p.projectors.apply_of_mem
            (b := d.degree + (B).p.degree m) ⟨_,hq⟩ (d.degree + b.degree)
          simp [e] at hp
          exact hp
    rw [hd] at h
    erw [proj_map r.r a.degree,h,topCoeff_proj,TensorProduct.tmul_smul,map_smul,smul_comm,
      ← map_smul,hs]

/-- Every shift in a tensor product persists at larger left labels.
The shifted target need not belong to the fundamental alcove. -/
theorem highest_translate (hle : b.val ≤ a.val)
    {Y : t.WeightModules k} {m n : Fin t.rank → ℕ}
    (hdeg : (fun i => (n i : ℤ)) - a.degree = (fun i => (m i : ℤ)) - b.degree)
    {v : (b.alcoveModule.tensor Y).obj.V}
    (hv : GradedHighest m (b.alcoveModule.tensor Y) v) :
    ∃ w, GradedHighest n (a.alcoveModule.tensor Y) w := by
  obtain ⟨d,he⟩ := a.exists_add_left b hle
  obtain ⟨r⟩ := d.retract_sum b a he
  obtain ⟨s,_,_,hs⟩ := sum_top he r
  have e : n = d.val + m := by
    ext i
    have h : (n i : ℤ) - a.val i = (m i : ℤ) - b.val i := congrFun hdeg i
    have hd : d.val i + b.val i = a.val i := congrFun he i
    rw [Pi.add_apply]
    omega
  rw [e]
  refine ⟨_, (d.alcoveVector_highest.tensor hv).map (prependTop r Y) ?_⟩
  intro hz
  have hc := topSlice_prependTop he r hs Y v
  erw [hz,map_zero,smul_zero] at hc
  exact b.topSlice_ne hv hc.symm

end CatLib.WZW.Weight
