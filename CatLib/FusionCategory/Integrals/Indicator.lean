/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:26:30 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Spaces
public import CatLib.FusionCategory.Integrals.Scaling

/-! # Indicators of finite tensor categories in positive degrees -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
  {D : C} (hD : IsDistinguishedObject D)

/-- A cointegral paired with a normalized left integral, as in (4.21). -/
structure Normalization (D : C) where
  functional : I.obj D ⟶ 𝟙_ (Center C)
  nonzero : functional ≠ 0
  element : 𝟙_ C ⟶ (I.obj D).1
  invariant : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) element
  normalized : element ≫ functional.f = 𝟙 _

include hD in
theorem exists_normalization : Nonempty (Normalization k a D) := by
  obtain ⟨l,nz⟩ := exists_nonzero k a hD
  obtain ⟨t,⟨ht,eq⟩,_⟩ := left_integrals k a hD l nz (𝟙 (𝟙_ C))
  exact ⟨l,nz,t,ht,eq⟩

/-- Definition 6.2, evaluated with any normalized pair. The argument n
counts closed strands, so the degree is n+1. -/
def value (v : Normalization k a D) (n : ℕ) : k :=
  (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
    (End.of (sweedlerPower k a (hD.isTensorInvertible k) v.invariant n ≫ v.functional.f))

theorem value_spec (v : Normalization k a D) (n : ℕ) :
    value k a hD v n • 𝟙 (𝟙_ C) =
      sweedlerPower k a (hD.isTensorInvertible k) v.invariant n ≫ v.functional.f :=
  congrArg End.asHom ((TensorCategory.unitEndEquiv (C := C) (k := k)).apply_symm_apply _)

/-- Independence of the choice of the nonzero cointegral and its normalization. -/
theorem value_independent (v w : Normalization k a D) (n : ℕ) :
    value k a hD v n = value k a hD w n := by
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' v.functional v.nonzero).mp
    (cointegral_dimension k a hD) w.functional
  have hf : r • v.functional.f = w.functional.f := congrArg Center.Hom.f hr
  have ht : r • w.element = v.element := by
    apply (left_integrals k a hD v.functional v.nonzero (𝟙 (𝟙_ C))).unique _ ⟨v.invariant,v.normalized⟩
    refine ⟨(left k a D).smul_mem r w.invariant, ?_⟩
    rw [Linear.smul_comp, ← Linear.comp_smul, hf, w.normalized]
  unfold value
  rw [scale_sweedler k a (hD.isTensorInvertible k) w.invariant v.invariant r ht,
    Linear.smul_comp, ← Linear.comp_smul, hf]

/-- Shimizu’s indicator in any positive degree. -/
def indicator (n : ℕ+) : k :=
  value k a hD (Classical.choice (exists_normalization k a hD)) (n.val - 1)

theorem indicator_eq (v : Normalization k a D) (n : ℕ) :
    indicator k a hD ⟨n+1, Nat.succ_pos n⟩ = value k a hD v n :=
  value_independent k a hD _ _ _

end CatLib.FusionCenter.Integrals
