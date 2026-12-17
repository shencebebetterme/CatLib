/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:54:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.PrimitiveIndicatorPeriod
public import CatLib.FusionCategory.Center.BraidedIndicatorProducts

/-! # Inversion of primitive indicators with a unit coordinate -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist) {N : ℕ} [NeZero N]
  (period : ∀ i, twistScalar ℂ r i ^ N = 1)

local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "H" => centerNormalizedS p r
local notation "ν" => generalizedIndicator p r ht
local notation "t" => twistScalar ℂ r
private abbrev mult (V : C) (i : L) : ℂ := Module.finrank ℂ (i.rep.1 ⟶ V)

include hs in
private theorem adjoint_entry (i j : L) : Hᴴ i j = H (fusionDualClass ℂ j) i := by
  change conj (r.sMatrix ℂ j i / D) = r.sMatrix ℂ (fusionDualClass ℂ j) i / D
  rw [sMatrix_dual_left,map_div₀,show conj D = D by simp only [map_sum,map_pow,sphericalDimension_real p hs]]

include hs ht period in
private theorem unit_degree_chart (m : ℕ) (unit : IsUnit ((m+1 : ℕ) : ZMod N))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (power : ∀ z : ℂ, z^N = 1 → σ z = z^(m+1))
    (π : Equiv.Perm L) (ε : L → ℂ) (col : ∀ i j, σ (H j i) = ε i * H j (π i))
    (move : ∀ i, σ.toRingEquiv.toRingHom.comp (hopfLinkCharacter r i) = hopfLinkCharacter r (π i))
    (V : C) (l : ℤ) (prim : IsCoprime ((m+1:ℕ):ℤ) l) (i : L) :
    ε i * ν (π i) V m l = (t i)^(-((m+1:ℕ):ℤ)*l) * mult V i := by
  let M := m+1
  have conjH (a b : L) : σ (Hᴴ a b) = ε a * Hᴴ (π a) b := by
    rw [adjoint_entry p hs r,adjoint_entry p hs r,col]
  have base := congrArg σ ((centerWindingOneFormula p hs r ht i V 0).symm.trans
    (generalizedIndicator_degree_one p r ht i V 1))
  change σ ((Hᴴ *ᵥ fun j : L => t j^(0+1) * mult V j) i) = σ (mult V i * (t i)⁻¹^1) at base
  simp only [Matrix.mulVec,dotProduct,Nat.zero_add,pow_one,map_sum,map_mul,map_inv₀,conjH,
    mult,map_natCast,power _ (period _),mul_assoc,←Finset.mul_sum] at base
  have one : ε i * ν (π i) V m 1 = (t i ^ M)⁻¹ * mult V i := by
    rw [centerWindingOneFormula p hs r ht,mul_comm ((t i^M)⁻¹)]
    exact base
  obtain ⟨u,hu⟩ := unit
  let k : ℕ := (((l : ZMod N)-1) * (u⁻¹ : (ZMod N)ˣ)).val
  have residue : (1 + (k:ℤ)*(M:ℤ)) ≡ l [ZMOD (N:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ N).mp
    simp only [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_natCast,k,ZMod.natCast_zmod_val,M]
    rw [←hu,mul_assoc,Units.inv_mul, mul_one]
    ring
  have cop : IsCoprime (M:ℤ) (1+(k:ℤ)*M) := ⟨-(k:ℤ),1,by ring⟩
  have shift := primitive_indicator_modEq p hs r ht period (π i) V m m _ _ prim cop (.refl _) residue.symm
  rw [shift,generalizedIndicator_add_turns,mul_left_comm,one]
  have twist : t (π i) = (t i ^ M)^M := by
    rw [←centerSquaredTwistSymmetry p hs r ht σ.toRingEquiv i (π i) (move i)]
    change σ (σ (t i)) = _
    rw [power _ (period i),map_pow,power _ (period i)]
  rw [twist,←mul_assoc]
  congr 1
  have nz := centerTwistScalar_ne_zero r i
  have z (a b : ℤ) (h : a ≡ b [ZMOD (N:ℤ)]) : (t i)^a = (t i)^b := by
    let v := Units.mk0 (t i) nz
    have vp : v^N = 1 := Units.ext (by simpa [v] using period i)
    simpa only [Units.val_zpow_eq_zpow_val,Units.val_mk0,v] using congrArg Units.val (zpow_eq_zpow_iff_modEq.mpr
      (h.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one vp)) : v^a=v^b)
  calc
    _ = (t i)^(-((M:ℤ)*M*k) - M) := by
      rw [sub_eq_add_neg,zpow_add₀ nz,_root_.zpow_neg,_root_.zpow_neg,_root_.zpow_mul,
        _root_.zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast,inv_pow]
    _ = _ := z _ _ (by convert residue.mul_left (-(M:ℤ)) using 1; ring)

include hs ht period in
private theorem inverse_unit_winding (m b : ℕ) (unit : IsUnit ((m+1:ℕ) : ZMod N))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (power : ∀ z : ℂ, z^N = 1 → σ z = z^(m+1))
    (V : C) (prim : IsCoprime ((b+1:ℕ):ℤ) (-((m+1:ℕ):ℤ))) (i : L) :
    ν i V b (-((m+1:ℕ):ℤ)) =
      ∑ j : L, σ (H i j) * ((t j ^ (m+1))⁻¹^(b+1) * mult V j) := by
  let M := m+1
  let e := (-(M:ZMod N)).val
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  let τ := (Complex.conjAe.restrictScalars ℚ).trans σ
  have res : (e:ℤ) ≡ -(M:ℤ) [ZMOD (N:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ N).mp (by simp [e])
  have sumres : e+M ≡ 0 [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [e]
  have act : τ ζ = ζ^e := by
    change σ (conj ζ) = _
    rw [←Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one (NeZero.ne N)),
      map_inv₀,power ζ root.pow_eq_one]
    apply inv_eq_of_mul_eq_one_left
    rw [←pow_add]
    simpa using pow_eq_pow_of_modEq sumres root.pow_eq_one
  rw [←windingOne_galois_of_unit p hs r ht period i V b _ prim (by simpa using unit.neg) root τ res act,
    centerWindingOneFormula p hs r ht]
  change σ (conj ((Hᴴ *ᵥ fun j : L => (t j)^(b+1) * mult V j) i)) = _
  have h (j : L) : conj (Hᴴ i j) = H i j := by
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_conj]
    exact congrArg (· / D) (sMatrix_swap r j i)
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,map_pow,h,mult,map_natCast,
    ←Complex.inv_eq_conj (ribbonTwist_norm_one r _),map_inv₀,power _ (period _)]

include hs ht period in
private theorem unit_degree_inversion (V : C) (a b : ℕ)
    (cop : IsCoprime ((a+1:ℕ):ℤ) ((b+1:ℕ):ℤ)) (unit : IsUnit ((a+1:ℕ): ZMod N)) :
    H *ᵥ (fun i : L => ν i V a ((b+1:ℕ):ℤ)) = (fun i : L => ν i V b (-((a+1:ℕ):ℤ))) := by
  obtain ⟨σ,power⟩ := CyclotomicProjection.power_automorphism (NeZero.pos N)
    ((ZMod.isUnit_iff_coprime (a+1) N).mp unit).symm
  obtain ⟨π,ε,sign,col,move⟩ := centerHopf_galois_permutation p hs r ht σ.toRingEquiv
  have chart := unit_degree_chart p hs r ht period a unit σ power π ε col move V _ cop
  funext i
  rw [inverse_unit_winding p hs r ht period a b unit σ power V cop.symm.neg_right]
  change (∑ j : L, H i j * ν j V a ((b+1:ℕ):ℤ)) = _
  rw [←Equiv.sum_comp π (fun j => H i j * ν j V a ((b+1:ℕ):ℤ))]
  apply Finset.sum_congr rfl
  intro j _
  change _ = σ.toRingEquiv (H i j) * _
  rw [col]
  have s : ε j * ε j = 1 := by rcases sign j with h|h <;> simp [h]
  have h := congrArg (ε j * ·) (chart j)
  rw [←mul_assoc,s,one_mul] at h
  rw [h]
  simp only [neg_mul,_root_.zpow_neg,_root_.zpow_mul,zpow_natCast,inv_pow]
  ring

include hs ht period in
private theorem unit_winding_inversion (V : C) (a b : ℕ)
    (cop : IsCoprime ((a+1:ℕ):ℤ) ((b+1:ℕ):ℤ)) (unit : IsUnit ((b+1:ℕ): ZMod N)) :
    Hᴴ *ᵥ (fun i : L => ν i V b (-((a+1:ℕ):ℤ))) = (fun i : L => ν i V a ((b+1:ℕ):ℤ)) := by
  obtain ⟨σ,power⟩ := CyclotomicProjection.power_automorphism (NeZero.pos N)
    ((ZMod.isUnit_iff_coprime (b+1) N).mp unit).symm
  obtain ⟨π,ε,sign,col,move⟩ := centerHopf_galois_permutation p hs r ht σ.toRingEquiv
  have chart := unit_degree_chart p hs r ht period b unit σ power π ε col move V _ cop.symm.neg_right
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  have adj (i j : L) : Hᴴ i j = H (fusionDualClass ℂ i) j := by
    rw [←adjoint_entry p hs r j i]
    exact congrArg (fun z : ℂ => star z) (congrArg (· / D) (sMatrix_swap r j i))
  funext i
  rw [←windingOne_galois_of_unit p hs r ht period i V a _ cop (by simpa using unit) root σ
    (Int.ModEq.refl ((b+1:ℕ):ℤ)) (power ζ root.pow_eq_one),centerWindingOneFormula p hs r ht]
  change (∑ j : L, Hᴴ i j * ν j V b (-((a+1:ℕ):ℤ))) = σ (∑ j : L, Hᴴ i j * ((t j)^(a+1) * mult V j))
  rw [←Equiv.sum_comp π (fun j => Hᴴ i j * ν j V b (-((a+1:ℕ):ℤ))),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have s : ε j * ε j = 1 := by rcases sign j with h|h <;> simp [h]
  have h := congrArg (ε j * ·) (chart j)
  rw [←mul_assoc,s,one_mul] at h
  rw [h,map_mul,map_mul,map_pow,power _ (period j)]
  simp only [mult,map_natCast,neg_mul_neg,_root_.zpow_mul,zpow_natCast]
  rw [adj i j,adj i (π j),show σ (H (fusionDualClass ℂ i) j) = _ from col j (fusionDualClass ℂ i)]
  ring

include hs ht period in
/-- The normalized Hopf matrix exchanges the degree and negative winding on
primitive positive index pairs having a unit coordinate at the twist period. -/
theorem primitive_unit_inversion (V : C) (a b : ℕ)
    (cop : IsCoprime ((a+1:ℕ):ℤ) ((b+1:ℕ):ℤ))
    (unit : IsUnit ((a+1:ℕ): ZMod N) ∨ IsUnit ((b+1:ℕ): ZMod N)) :
    H *ᵥ (fun i : L => ν i V a ((b+1:ℕ):ℤ)) = (fun i : L => ν i V b (-((a+1:ℕ):ℤ))) := by
  rcases unit with h|h
  · exact unit_degree_inversion p hs r ht period V a b cop h
  · rw [←unit_winding_inversion p hs r ht period V a b cop h,Matrix.mulVec_mulVec,
      mul_eq_one_comm.mpr (centerNormalizedS_unitary p hs r ht),Matrix.one_mulVec]

include hs ht period in
/-- Linear-functional form of primitive inversion for either unit coordinate. -/
theorem centerIndicator_unit_inversion (V : C) (a b : ℕ)
    (cop : IsCoprime ((a+1:ℕ):ℤ) ((b+1:ℕ):ℤ))
    (unit : IsUnit ((a+1:ℕ): ZMod N) ∨ IsUnit ((b+1:ℕ): ZMod N))
    (v : EuclideanSpace ℂ L) :
    centerIndicator p r ht V a ((b+1:ℕ):ℤ) (centerModularRepresentation p hs r ht ModularGroup.S v) =
      centerIndicator p r ht V b (-((a+1:ℕ):ℤ)) v := by
  let s := centerModularRepresentation p hs r ht ModularGroup.S
  let F := centerIndicatorLinear p r ht V a ((b+1:ℕ):ℤ)
  let G := centerIndicatorLinear p r ht V b (-((a+1:ℕ):ℤ))
  change F (s v) = G v
  have same : F.comp s.toLinearEquiv.toLinearMap = G := by
    apply (EuclideanSpace.basisFun L ℂ).toBasis.ext
    intro i
    change centerIndicator p r ht V a _ (s (CongruenceProjection.basisVector i)) =
      centerIndicator p r ht V b _ (CongruenceProjection.basisVector i)
    have entry (j : L) : s (CongruenceProjection.basisVector i) j = H i j :=
      (exists_center_modular_representation p hs r ht).choose_spec.1 i j
    unfold centerIndicator
    simp_rw [entry]
    simpa [CongruenceProjection.basisVector,PiLp.single_apply,Matrix.mulVec,dotProduct] using
      congrFun (primitive_unit_inversion p hs r ht period V a b cop unit) i
  exact DFunLike.congr_fun same v

end CatLib.FusionCenter
