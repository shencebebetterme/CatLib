/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:27:12 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.AllDegrees
public import CatLib.CategoryTheory.Linear.ScaleIso
public import CatLib.CategoryTheory.Linear.SchurIso

/-! # Rescaling the pivotal isomorphism and Shimizu's trace invariant -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

private theorem power_scale {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (c : k) (u v : M ≃ₗ[k] M) (h : ∀ x, u x = c • v x) (r : ℕ) (x : M) :
    (u ^ r) x = c ^ r • (v ^ r) x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_succ',pow_succ']
    change u ((u ^ r) x) = (c * c ^ r) • v ((v ^ r) x)
    rw [h,ih,map_smul,mul_smul]

private theorem zpower_scale {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (c : k) (hc : c ≠ 0) (u v : M ≃ₗ[k] M) (h : ∀ x, u x = c • v x) (r : ℤ) :
    (u ^ r).toLinearMap = c ^ r • (v ^ r).toLinearMap := by
  ext x
  change (u ^ r) x = c ^ r • (v ^ r) x
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact power_scale _ _ _ h n x
  | negSucc n =>
    have hi (y : M) : u⁻¹ y = c⁻¹ • v⁻¹ y := by
      apply u.injective
      change u (u.symm y) = u (c⁻¹ • v.symm y)
      rw [u.apply_symm_apply,h,map_smul,v.apply_symm_apply,smul_inv_smul₀ hc]
    rw [zpow_negSucc,zpow_negSucc,zpow_negSucc,← inv_pow,← inv_pow,← inv_pow]
    exact power_scale _ _ _ hi _ _

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

def rescale (V : PivotalPair C) (c : kˣ) : PivotalPair C :=
  ⟨V.obj, scaleIsoByUnit c V.lift⟩

theorem dual_rescale (V : PivotalPair C) (c : kˣ) :
    dual (rescale k V c) = rescale k (dual V) c⁻¹ := by
  apply congrArg (fun i => (⟨(V.objᘁ : C),i⟩ : PivotalPair C))
  apply Iso.ext
  change ((↑c⁻¹ : k) • V.lift.inv)ᘁ = (↑c⁻¹ : k) • V.lift.invᘁ
  simp [rightAdjointMate]

theorem step_scale (V : PivotalPair C) (c : kˣ) (n : ℕ)
    (f : 𝟙_ C ⟶ tensorPowerObject V.obj (n+1)) :
    step k (rescale k V c) n f = (c : k)⁻¹ • step k V n f := by
  change (𝟙_ C ⟶ V.obj ⊗ tensorPowerObject V.obj n) at f
  obtain ⟨g,rfl⟩ := exists_cup f
  rw [step_apply,step_apply]
  erw [rotate_cup k (rescale k V c) g, rotate_cup k V g]
  simp [rescale,scaleIsoByUnit]

theorem positive_scale (V : PivotalPair C) (c : kˣ) (n : ℕ) (r : ℤ) :
    positive k (rescale k V c) n r = (c : k) ^ (-r) * positive k V n r := by
  unfold positive
  rw [zpower_scale _ (inv_ne_zero c.ne_zero) _ _ (step_scale k V c n),
    map_smul,smul_eq_mul,inv_zpow,zpow_neg]
  rfl

theorem empty_scale (V : PivotalPair C) (c : kˣ) (r : ℕ) :
    empty k (rescale k V c) r = (c : k) ^ r * empty k V r := by
  have h : Linear.rightComp k (𝟙_ C) (closure (rescale k V c)) =
      (c : k) • Linear.rightComp k (𝟙_ C) (closure V) := by
    ext
    simp [closure,rescale,scaleIsoByUnit,leftQuantumTrace]
  unfold empty
  rw [h,smul_pow,map_smul,smul_eq_mul]

/-- Formula (5.2) for every integer degree and winding. -/
theorem indicator_scale (V : PivotalPair C) (c : kˣ) (n r : ℤ) :
    indicator k (rescale k V c) n r = (c : k) ^ (-r) * indicator k V n r := by
  match n,r with
  | .ofNat (m+1), r => exact positive_scale k V c m r
  | .negSucc m, r => simp [indicator,dual_rescale,positive_scale]
  | .ofNat 0, .ofNat r => simp [indicator,dual_rescale,empty_scale]
  | .ofNat 0, .negSucc r => simp [indicator,empty_scale,pow_succ,zpow_add₀ c.ne_zero]

/-- The product in §5.3 cancels the dependence on a choice of lift. -/
def traceInvariant (V : PivotalPair C) (n : ℤ) : k :=
  indicator k V n 1 * indicator k V 0 (-1)

theorem independent {X : C} (h : Function.Bijective (algebraMap k (End X)))
    (p q : X ≅ (doubleDual C).obj X) (n : ℤ) :
    traceInvariant k ⟨X,p⟩ n = traceInvariant k ⟨X,q⟩ n := by
  obtain ⟨c,hc⟩ := exists_unit_smul_iso h p q
  rw [show p = scaleIsoByUnit c q from Iso.ext hc]
  change traceInvariant k (rescale k ⟨X,q⟩ c) n = _
  unfold traceInvariant
  rw [indicator_scale,indicator_scale]
  simp only [neg_neg,zpow_neg,zpow_one]
  rw [mul_mul_mul_comm,inv_mul_cancel₀ c.ne_zero,one_mul]

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- Theorem 5.6, using the transported lift on the target. -/
theorem traceInvariant_map (V : PivotalPair C) (n : ℤ) :
    traceInvariant k (image F V) n = traceInvariant k V n := by
  unfold traceInvariant
  rw [indicator_map k F V,indicator_map k F V 0]


end CatLib.FusionCenter.PivotalPair
