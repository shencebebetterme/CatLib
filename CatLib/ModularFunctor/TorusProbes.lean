/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:06:46 +08:00
-/
module

public import CatLib.ModularFunctor.ClosedExchange
public import CatLib.Modular.PrimitiveSlope

/-! # Natural curve operators on the weighted torus

An oriented simple closed curve on the torus is specified by a primitive
column. A matrix completing it to a basis is not part of the curve. We
descend the meridian operator to this orbit by showing invariance under
every integer shear and every change of weight. Conversely the existence
of covariant curve operators with the two standard sewing evaluations
forces modularity without specifying the action of a rotation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

namespace TorusMaslov

/-- First column of the underlying mapping class. -/
def column (g : Weighted) (i : Fin 2) : ℤ := g.base i 0

/-- Oriented primitive slopes, described by all possible completions
to an integral basis with determinant one. -/
abbrev Slope := Set.range column

def slope (g : Weighted) : Slope := ⟨column g, g, rfl⟩

def turn : Weighted := ⟨ModularGroup.S, 1⟩
def shear : Weighted := ⟨ModularGroup.T, 1⟩
def weight : Weighted := extension.inl (.ofAdd 1)

private theorem same_column {g h : Weighted} (e : slope g = slope h) :
    ∃ m n : ℤ, g = h * shear ^ m * weight ^ n := by
  obtain ⟨m, hm⟩ := exists_mul_T_of_first_column (A := h.base) (B := g.base)
    (fun i => congrFun (congrArg Subtype.val e) i)
  have mem : (h * shear ^ m)⁻¹ * g ∈ extension.inl.range := by
    rw [extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      map_mul, map_zpow]
    change (h.base * ModularGroup.T ^ m)⁻¹ * g.base = 1
    rw [hm, inv_mul_cancel]
  obtain ⟨n, hn⟩ := mem
  refine ⟨m, n.toAdd, ?_⟩
  rw [weight, ← map_zpow, show (.ofAdd (1 : ℤ) : Multiplicative ℤ) ^ n.toAdd = n from
    unitWeight_pow n.toAdd, hn, mul_inv_cancel_left]

section Descent
variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
  (ρ : Weighted →* (M ≃ₗ[k] M)) (f : Module.End k M)

private def stabilizer : Subgroup Weighted where
  carrier := {g | ∀ x, ρ g (f x) = f (ρ g x)}
  one_mem' := by intro x; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh x
    rw [map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hh, hg]
  inv_mem' := by
    intro g hg x
    rw [map_inv]
    apply (ρ g).injective
    change ρ g ((ρ g).symm (f x)) = ρ g (f ((ρ g).symm x))
    rw [hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- A meridian operator commuting with the shear and change of weight
uniquely determines its values on all primitive curves. -/
theorem descend (ht : ∀ x, ρ shear (f x) = f (ρ shear x))
    (hz : ∀ x, ρ weight (f x) = f (ρ weight x)) :
    ∃! P : Slope → Module.End k M, ∀ g, P (slope g) = (ρ g).conj f := by
  let P (s : Slope) := (ρ s.property.choose).conj f
  have hu (g : Weighted) : P (slope g) = (ρ g).conj f := by
    let h := (slope g).property.choose
    have he : slope h = slope g := Subtype.ext (slope g).property.choose_spec
    obtain ⟨m, n, heq⟩ := same_column he
    have hs : shear ^ m * weight ^ n ∈ stabilizer ρ f :=
      (stabilizer ρ f).mul_mem ((stabilizer ρ f).zpow_mem ht m) ((stabilizer ρ f).zpow_mem hz n)
    let z := shear ^ m * weight ^ n
    have comm : ∀ x, ρ z (f x) = f (ρ z x) := hs
    change (ρ h).conj f = _
    rw [heq, mul_assoc, map_mul]
    change (ρ g * ρ z).conj f = _
    ext x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, LinearEquiv.mul_apply, comm]
    change ρ g (f (ρ z ((ρ z).symm ((ρ g).symm x)))) = _
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨P, hu, fun Q hQ => ?_⟩
  funext s
  obtain ⟨s, g, rfl⟩ := s
  exact (hQ g).trans (hu g).symm

end Descent
end TorusMaslov

open TorusMaslov

section Necessity

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] [BraidedCategory C] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k

/-- Covariance under changes of marking and the two cut evaluations.
On the longitude it suffices to specify the action on the vacuum. -/
def HasTorusProbes : Prop :=
  ∃ (ρ : Weighted →* ((V) ≃ₗ[k] (V))) (P : Slope → L → Module.End k (V)),
    (∀ (g h : Weighted) a x, ρ g (P (slope h) a x) = P (slope (g*h)) a (ρ g x)) ∧
    (∀ a x, P (slope 1) a x = x ≫ handleEncircling k r a) ∧
    (∀ a, P (slope turn) a (handleVacuum k) = handleBasis k a)

/-- A compatible family of curve insertions already forces modularity.
The representation is arbitrary and no entry of the S-move is given. -/
theorem isModular_of_torusProbes (h : HasTorusProbes k r) : r.IsModular k := by
  obtain ⟨ρ, P, cov, mer, lon⟩ := h
  refine isModular_of_handleExchange k r (ρ turn⁻¹).toLinearMap (ρ turn⁻¹).injective fun a => ?_
  have eq := cov turn⁻¹ turn a (handleVacuum k)
  rw [lon, inv_mul_cancel, mer] at eq
  exact eq

end Necessity

section Sufficiency

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k
local notation "E" => vacuumTorusCoordinates (C := C) k

set_option maxRecDepth 2400 in
private theorem weighted_basis (hm : r.IsModular k) (δ : kˣ)
    (hδ : (δ : k) ^ 2 = ∑ i : L, ribbonSimpleDimensionOver k r i ^ 2) :
    ∃ ρ : Weighted →* ((V) ≃ₗ[k] (V)),
      (∀ x, handleExchange k r hm hδ (ρ turn x) = x) ∧
      (∀ x, E (ρ shear x) = diagonal (twistScalar k r) *ᵥ E x) ∧
      (∀ x, ρ weight x = (positiveGaussSum k r / (δ : k)) • x) := by
  obtain ⟨σ, hs, ht, hw⟩ := closedExchange_weighted k r hm δ hδ
  let e := closedCoordinates k r ≪≫ₗ (E).symm
  let ρ := (MulAut.conj e).toMonoidHom.comp σ
  have conj (g : Weighted) (x : V) : ρ g (e x) = e (σ g x) := by
    change (MulAut.conj e (σ g)) (e x) = _
    rw [MulAut.conj_apply, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    change e (σ g (e.symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [conj, turn, hs]
    exact closedExchange_inverse k r hm δ hδ y
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [conj, shear, ht]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact closedCoordinates_meridian k r y
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [conj, weight, hw, zpow_one, ← map_smul]
    rfl

theorem hasTorusProbes (hm : r.IsModular k) : HasTorusProbes k r := by
  obtain ⟨δ, hδ, -⟩ := exists_linkedExchange k r hm
  obtain ⟨ρ, hs, ht, hw⟩ := weighted_basis k r hm δ hδ
  let f (a : L) : Module.End k (V) := Linear.rightComp k (𝟙_ C) (handleEncircling k r a)
  have ev (a : L) (x : V) (i : L) :
      E (f a x) i = r.sMatrix k i a / ribbonSimpleDimensionOver k r i * E x i := by
    change E (x ≫ handleEncircling k r a) i = _
    rw [vacuumTorusCoordinates_encircling, toLin'_apply, hopfDiagonal, mulVec_diagonal]
  have shearFix (a : L) (x : V) : ρ shear (f a x) = f a (ρ shear x) := by
    apply (E).injective
    funext i
    rw [ht, mulVec_diagonal, ev, ev, ht, mulVec_diagonal, mul_left_comm]
  have weightFix (a : L) (x : V) : ρ weight (f a x) = f a (ρ weight x) := by
    rw [hw, hw, map_smul]
  choose P hp using fun a : L => (descend ρ (f a) (shearFix a) (weightFix a)).exists
  refine ⟨ρ, fun s a => P a s, ?_, ?_, ?_⟩
  · intro g h a x
    dsimp only
    rw [hp, hp, LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, map_mul,
      LinearEquiv.mul_apply]
    change _ = ρ g (ρ h (f a ((ρ h).symm ((ρ g).symm (ρ g x)))))
    rw [LinearEquiv.symm_apply_apply]
  · intro a x
    dsimp only
    rw [hp, map_one, LinearEquiv.conj_apply_apply]
    rfl
  · intro a
    dsimp only
    rw [hp, LinearEquiv.conj_apply_apply, ← handleLongitude_vacuum]
    apply (handleExchange k r hm hδ).injective
    rw [hs, handleExchange_longitude]
    have inv (x : V) : (ρ turn).symm x = handleExchange k r hm hδ x :=
      (hs ((ρ turn).symm x)).symm.trans (by rw [LinearEquiv.apply_symm_apply])
    rw [inv]
    rfl

theorem isModular_iff_torusProbes : r.IsModular k ↔ HasTorusProbes k r :=
  ⟨hasTorusProbes k r, isModular_of_torusProbes k r⟩

end Sufficiency
end CatLib.ModularFunctor
