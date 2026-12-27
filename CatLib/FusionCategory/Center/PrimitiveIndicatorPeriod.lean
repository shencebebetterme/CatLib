/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:26:41 +08:00
-/
module

public import CatLib.FusionCategory.Center.CongruenceVacuum
public import CatLib.FusionCategory.Center.WindingOneRescaling
public import CatLib.NumberTheory.IndicatorCyclotomicField
public import CatLib.Modular.CongruenceDescent
public import Mathlib.Data.ZMod.Units

/-! # Congruence of primitive generalized indicators at the twist level -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix IntermediateField
open scoped Classical Matrix IntermediateField
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist) {N : ℕ} [NeZero N]
  (period : ∀ i, twistScalar ℂ r i ^ N = 1)
local notation "ν" => generalizedIndicator p r ht

include hs ht period
omit [NeZero N] in
/-- Winding one is periodic in the positive degree at the common twist level. -/
theorem windingOne_degree_modEq (i : SimpleClass (Center C)) (V : C) (a b : ℕ)
    (deg : a+1 ≡ b+1 [MOD N]) : ν i V a 1 = ν i V b 1 := by
  rw [centerWindingOneFormula p hs r ht,centerWindingOneFormula p hs r ht]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [pow_eq_pow_of_modEq deg (period j)]

include hs
/-- On any primitive winding which is a unit at the twist level, the
Galois action on the winding-one indicator is determined by its residue. -/
theorem windingOne_galois_of_unit (i : SimpleClass (Center C)) (V : C) (m : ℕ) (l : ℤ)
    (prim : IsCoprime ((m+1:ℕ):ℤ) l) (unit : IsUnit (l : ZMod N))
    {ζ : ℂ} (root : IsPrimitiveRoot ζ N) (σ : ℂ ≃ₐ[ℚ] ℂ) {e : ℕ}
    (residue : e ≡ l [ZMOD (N:ℤ)]) (power : σ ζ = ζ^e) : σ (ν i V m 1) = ν i V m l := by
  have h : σ ζ = ζ ^ l := by
    rw [power, ← zpow_natCast]
    exact zpow_eq_of_period (root.ne_zero (NeZero.ne N)) root.pow_eq_one residue
  simpa only [one_mul] using generalizedIndicator_galois p hs r ht period i V m 1 l prim
    ((ZMod.coe_int_isUnit_iff_isCoprime l N).mp unit) root σ h

/-- For a spherical fusion category, actual generalized indicators at any two
primitive positive-degree indices congruent modulo a common twist level agree.
Both windings can be arbitrary integers. -/
theorem primitive_indicator_modEq (i : SimpleClass (Center C)) (V : C) (a b : ℕ) (l t : ℤ)
    (al : IsCoprime ((a+1:ℕ):ℤ) l) (bt : IsCoprime ((b+1:ℕ):ℤ) t)
    (degree : a+1 ≡ b+1 [MOD N]) (winding : l ≡ t [ZMOD (N:ℤ)]) :
    ν i V a l = ν i V b t := by
  let A : ℤ := (a+1:ℕ)
  let B : ℤ := (b+1:ℕ)
  have base : IsCoprime (l : ZMod N) (A : ZMod N) := by
    simpa [A] using al.symm.map (Int.castRingHom (ZMod N))
  obtain ⟨k,hk⟩ := CongruenceProjection.exists_unit_shear base
  let u := l + k*A
  let v := t + k*B
  have uunit : IsUnit (u : ZMod N) := by simpa [u] using hk
  have parity : u ≡ v [ZMOD (N:ℤ)] :=
    winding.add ((Int.natCast_modEq_iff.mpr degree).mul_left (k:ℤ))
  have vunit : IsUnit (v : ZMod N) := ((ZMod.intCast_eq_intCast_iff _ _ N).mpr parity) ▸ uunit
  have shear (x y : ℤ) (h : IsCoprime x y) : IsCoprime x (y+k*x) := by
    obtain ⟨m,n,h⟩ := h
    exact ⟨m-n*k,n,by linear_combination h⟩
  let e := (u:ZMod N).val
  have lift : (e:ZMod N) = u := ZMod.natCast_zmod_val _
  have eu : (e:ℤ) ≡ u [ZMOD (N:ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ N).mp (by simpa using lift)
  obtain ⟨σ,action⟩ := CyclotomicProjection.power_automorphism (NeZero.pos N)
    (((ZMod.isUnit_iff_coprime e N).mp (lift ▸ uunit)).symm)
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  have left := windingOne_galois_of_unit p hs r ht period i V a u (shear A l al) uunit root σ eu (action ζ root.pow_eq_one)
  have right := windingOne_galois_of_unit p hs r ht period i V b v (shear B t bt) vunit root σ (eu.trans parity) (action ζ root.pow_eq_one)
  have equal := left.symm.trans ((congrArg σ (windingOne_degree_modEq p hs r ht period i V a b degree)).trans right)
  change ν i V a (l+k*((a+1:ℕ):ℤ)) = ν i V b (t+k*((b+1:ℕ):ℤ)) at equal
  rw [generalizedIndicator_add_turns,generalizedIndicator_add_turns] at equal
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero
    ((twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)).isUnit.ne_zero))) equal

/-- The same periodicity holds for every complex linear combination of
external central simples. -/
theorem centerIndicator_primitive_modEq (V : C) (a b : ℕ) (l t : ℤ)
    (al : IsCoprime ((a+1:ℕ):ℤ) l) (bt : IsCoprime ((b+1:ℕ):ℤ) t)
    (degree : a+1 ≡ b+1 [MOD N]) (winding : l ≡ t [ZMOD (N:ℤ)]) (v) :
    centerIndicator p r ht V a l v = centerIndicator p r ht V b t v := by
  apply Finset.sum_congr rfl
  intro i _
  rw [primitive_indicator_modEq p hs r ht period i V a b l t al bt degree winding]

include hs
/-- A primitive positive-degree index congruent to (1,0) gives exactly its
degree-one multiplicity functional. This conclusion compares actual rotation
traces before constructing a modular-group action on indicator indices. -/
theorem primitive_indicator_one_zero (i : SimpleClass (Center C)) (V : C) (m : ℕ) (l : ℤ)
    (prim : IsCoprime ((m+1:ℕ):ℤ) l) (deg : m+1 ≡ 1 [MOD N]) (wind : l ≡ 0 [ZMOD (N:ℤ)]) :
    ν i V m l = ν i V 0 0 := by
  apply primitive_indicator_modEq p hs r ht period i V m 0 l 0 prim _ deg wind
  exact ⟨1,0,by norm_num⟩

/-- At the other coordinate row, every primitive positive-degree index
congruent to (0,1) gives the same twist-free Hopf sum. -/
theorem primitive_indicator_zero_one (i : SimpleClass (Center C)) (V : C) (m : ℕ) (l : ℤ)
    (prim : IsCoprime ((m+1:ℕ):ℤ) l) (deg : N ∣ m+1) (wind : l ≡ 1 [ZMOD (N:ℤ)]) :
    ν i V m l = ((centerNormalizedS p r)ᴴ *ᵥ (fun j : SimpleClass (Center C) =>
      (Module.finrank ℂ (j.rep.1 ⟶ V) : ℂ))) i := by
  rw [←(windingOne_rescale p hs r ht period i V m l prim wind).1,centerWindingOneFormula p hs r ht]
  apply Finset.sum_congr rfl
  intro j _
  have pow := (ribbonTwistLevel_dvd_iff r (m+1)).mp (((ribbonTwistLevel_dvd_iff r N).mpr period).trans deg) j
  simp only [pow,one_mul]

end CatLib.FusionCenter
