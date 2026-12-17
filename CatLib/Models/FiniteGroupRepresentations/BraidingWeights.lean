/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:09:30 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.BraidingSubgroup
public import CatLib.GroupTheory.CharacterCount
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The skew pairing on the support of a symmetry of Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] [Fintype G]
local notation "RepG" => FDRep ℂ G
local notation "L" => Mon.X (functionAlgebra ℂ G)
local notation "B" => Pi.basisFun ℂ G
namespace Crossing
variable (b : SymmetricCategory (FDRep ℂ G)) {V W : FDRep ℂ G}
local notation "br" => SymmetricCategory.toBraidedCategory (self := b)
local notation "A" => support (br)

omit [Fintype G] in
theorem symmetry {g h : G} {v : V} {w : W}
    (a : Degree (br) g v) (d : Degree (br) h w) :
    W.ρ g w ⊗ₜ[ℂ] v = w ⊗ₜ[ℂ] V.ρ h⁻¹ v := by
  have e := congrArg (fun f => f.hom.hom.hom (w ⊗ₜ[ℂ] V.ρ h⁻¹ v)) (b.symmetry W V)
  change cross (br) V W (cross (br) W V (w ⊗ₜ[ℂ] V.ρ h⁻¹ v)) = w ⊗ₜ[ℂ] V.ρ h⁻¹ v at e
  rw [d, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
  exact (a W w).symm.trans e

theorem exists_weight (g h : A) :
    ∃ z : ℂˣ, ∀ (V : RepG) (v : V), Degree (br) g.val v → V.ρ h.val v = (z : ℂ) • v := by
  obtain ⟨W,w,n,d⟩ := witness (br) h⁻¹
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ n
  let z := l (W.ρ g.val w)
  have act (V : RepG) (v : V) (a : Degree (br) g.val v) : V.ρ h.val v = z • v := by
    have e := symmetry b a d
    have t := congrArg (fun x => TensorProduct.lid ℂ V (l.rTensor V x)) e.symm
    change l w • V.ρ h.val⁻¹⁻¹ v = z • v at t
    simpa [hl] using t
  have nz : z ≠ 0 := by
    obtain ⟨V,v,m,a⟩ := witness (br) g
    intro e
    have t := congrArg (V.ρ h.val⁻¹) (act V v a)
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, e, zero_smul,map_zero] at t
    exact m t
  exact ⟨Units.mk0 z nz,act⟩

def weight (g h : A) := (exists_weight b g h).choose

theorem weight_act {g : A} (h : A) {v : V} (a : Degree (br) g.val v) :
    V.ρ h.val v = (weight b g h : ℂ) • v := (exists_weight b g h).choose_spec V v a

theorem weight_smul {g : A} {v : V} (nv : v ≠ 0) (a : Degree (br) g.val v) (h : A) (z : ℂˣ)
    (e : V.ρ h.val v = (z : ℂ) • v) : weight b g h = z :=
  Units.ext ((smul_left_injective ℂ nv) ((weight_act b (g := g) h a).symm.trans e))

def character (g : A) : A →* ℂˣ where
  toFun := weight b g
  map_one' := by
    obtain ⟨V,v,n,a⟩ := witness (br) g
    apply weight_smul b n a
    rw [Subgroup.coe_one, map_one, Units.val_one, one_smul]
    rfl
  map_mul' x y := by
    obtain ⟨V,v,n,a⟩ := witness (br) g
    apply weight_smul b n a
    rw [Subgroup.coe_mul,map_mul,Module.End.mul_apply,weight_act b y a,map_smul,
      weight_act b x a,Units.val_mul,smul_smul,mul_comm]

theorem skew (g h : A) : character b h g = (character b g h)⁻¹ := by
  obtain ⟨V,v,n,a⟩ := witness (br) g
  obtain ⟨W,w,m,d⟩ := witness (br) h
  have e := symmetry b a d
  rw [weight_act b g d, ← Subgroup.coe_inv, weight_act b (g := g) h⁻¹ a,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] at e
  rw [← map_inv]
  exact Units.ext ((smul_left_injective ℂ (pure_ne_zero m n)) e)

def pairing : A →* (A →* ℂˣ) where
  toFun := character b
  map_one' := by
    ext h
    rw [skew, map_one, inv_one]
    rfl
  map_mul' x y := by
    ext h
    rw [skew, map_mul, mul_inv, MonoidHom.mul_apply, ← skew, ← skew]

theorem pairing_injective : Function.Injective (pairing b) := by
  intro g h eq
  let v : G → ℂ := B 1
  have t : (L).ρ g.val v = (L).ρ h.val v := by
    rw [← sum_part (br) (V := L) v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases n : part (br) (V := L) x v = 0
    · rw [n,map_zero,map_zero]
    let a : A := ⟨x,L,_,n,part_degree (br) (V := L) v x⟩
    have e : character b a g = character b a h := by
      rw [skew b g a, skew b h a]
      exact congrArg (fun f : (A) →* ℂˣ => (f a)⁻¹) eq
    rw [weight_act b (g := a) g (part_degree _ _ _), weight_act b (g := a) h (part_degree _ _ _)]
    exact congrArg (fun z : ℂˣ => (z : ℂ) • part (br) (V := L) x v) e
  change leftRegular g.val (B 1) = leftRegular h.val (B 1) at t
  rw [leftRegular_basis,leftRegular_basis,mul_one,mul_one] at t
  exact Subtype.ext ((B).injective t)

def perfect : A ≃* (A →* ℂˣ) := by
  let : CommGroup (A) := { (inferInstance : Group (A)) with mul_comm := mul_comm' }
  exact MulEquiv.ofBijective (pairing b) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨pairing_injective b, (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ..).symm⟩)

theorem invariant (x : G) (g h : A) :
    perfect b (MulAut.conjNormal x g) (MulAut.conjNormal x h) = perfect b g h := by
  obtain ⟨V,v,n,a⟩ := witness (br) g
  have m : V.ρ x v ≠ 0 := by
    intro e
    have t := congrArg (V.ρ x⁻¹) e
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,map_one,map_zero] at t
    exact n t
  refine weight_smul b (g := MulAut.conjNormal x g) m (a.translate x) (MulAut.conjNormal x h) (weight b g h) ?_
  change V.ρ (x*h.val*x⁻¹) (V.ρ x v) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply,
    weight_act b h a, map_smul]

end Crossing
end CatLib.FiniteGroupRepresentations
