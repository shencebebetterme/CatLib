/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:52:56 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Center
public import CatLib.TwoCategory.Local.Ordered.Subgroup
public import Mathlib.GroupTheory.DoubleCoset

/-! # Double cosets and invertible interfaces

For subgroups `H` and `K` of an arbitrary group, the interfaces in the
ordered powerset model form the powerset of the double coset space
`K ∖ G / H`. Their relative product is set multiplication. An invertible
interface exists exactly when the two subgroups are conjugate.
This gives a noncommutative source of Morita transport for algebras
in the ordered centers.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G] (H K : Subgroup G)

/-- Taking the preimage of the set of double cosets is saturation
on both sides. -/
theorem doubleSaturation (X : Set G) :
    DoubleCoset.mk K H ⁻¹' (DoubleCoset.mk K H '' X) = (K : Set G) * X * (H : Set G) := by
  ext g
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨k,hk,h,hh,rfl⟩ := DoubleCoset.eq.mp e
    exact Set.mul_mem_mul (Set.mul_mem_mul hk hx) hh
  · intro hg
    obtain ⟨y,hy,h,hh,rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨k,hk,x,hx,rfl⟩ := Set.mem_mul.mp hy
    exact ⟨x,hx,DoubleCoset.eq.mpr ⟨k,hk,h,hh,rfl⟩⟩

theorem double_fixed (x : subgroup H ⟶ subgroup K) :
    DoubleCoset.mk K H ⁻¹' (DoubleCoset.mk K H '' x.val) = x.val := by
  rw [doubleSaturation]
  exact (congrArg (fun u => u * (H : Set G)) x.property.1).trans x.property.2

/-- A set of double cosets defines a bimodule by preimage. -/
def liftDouble (D : Set (DoubleCoset.Quotient (K : Set G) H)) :
    subgroup H ⟶ subgroup K := by
  let X := DoubleCoset.mk K H ⁻¹' D
  have p : (K : Set G) * X * (H : Set G) = X := by
    unfold X
    rw [← doubleSaturation, Set.image_preimage_eq _ (show Function.Surjective
      (DoubleCoset.mk K H) from fun q => ⟨q.out,DoubleCoset.out_eq' q⟩)]
  have h : (H : Set G) * (H : Set G) = H := idem (subgroup H).alg
  have k : (K : Set G) * (K : Set G) = K := idem (subgroup K).alg
  refine ⟨X,?_,?_⟩
  · change (K : Set G) * X = X
    exact (congrArg (fun y => (K : Set G) * y) p.symm).trans (by
      rw [← mul_assoc, ← mul_assoc, k, p])
  · change X * (H : Set G) = X
    exact (congrArg (fun y => y * (H : Set G)) p.symm).trans (by rw [mul_assoc, h, p])

/-- Classification of all interfaces, including the order on their maps. -/
def doubleCosets : (subgroup H ⟶ subgroup K) ≃o Set (DoubleCoset.Quotient (K : Set G) H) where
  toFun x := DoubleCoset.mk K H '' x.val
  invFun := liftDouble H K
  left_inv x := Subtype.ext (double_fixed H K x)
  right_inv D := Set.image_preimage_eq D (show Function.Surjective (DoubleCoset.mk K H)
    from fun q => ⟨q.out,DoubleCoset.out_eq' q⟩)
  map_rel_iff' := by
    intro x y
    change (DoubleCoset.mk K H '' x.val ⊆ DoubleCoset.mk K H '' y.val) ↔ x.val ⊆ y.val
    refine ⟨fun e => ?_, Set.image_mono⟩
    have h := Set.preimage_mono (f := DoubleCoset.mk K H) e
    rwa [double_fixed, double_fixed] at h

/-- The bicategory of interfaces at this pair of algebras has the
locally discrete presentation on the double coset powerset. -/
def interfaceCosets :
    Biequivalence (LocallyDiscrete (Interface (subgroup H) (subgroup K)))
      (LocallyDiscrete (Set (DoubleCoset.Quotient (K : Set G) H))) :=
  liftEquivalence ((interfaces _ _).trans (doubleCosets H K))

/-- Compose two interfaces by forming products of representatives and
then projecting to the outer double coset space. -/
theorem doubleCosets_comp {L : Subgroup G}
    (x : subgroup H ⟶ subgroup K) (y : subgroup K ⟶ subgroup L) :
    doubleCosets H L (x ≫ y) = DoubleCoset.mk L H '' (y.val * x.val) := rfl

variable {H K} {g : G}

/-- A translating coset with coincident left and right descriptions. -/
def wall (h : (K : Set G) * {g} = {g} * (H : Set G)) :
    subgroup H ⟶ subgroup K := by
  have hh : (H : Set G) * (H : Set G) = H := idem (subgroup H).alg
  refine ⟨{g} * (H : Set G), ?_, ?_⟩
  · change (K : Set G) * ({g} * (H : Set G)) = _
    rw [← mul_assoc, h, mul_assoc, hh]
  · change {g} * (H : Set G) * (H : Set G) = _
    rw [mul_assoc, hh]

theorem inverse_wall (h : (K : Set G) * {g} = {g} * (H : Set G)) :
    (H : Set G) * {g⁻¹} = {g⁻¹} * (K : Set G) := by
  have e : {g⁻¹} * ((K : Set G) * {g}) = (H : Set G) := by
    rw [h, ← mul_assoc, Set.singleton_mul_singleton, inv_mul_cancel,
      Set.singleton_one, one_mul]
  exact (congrArg (fun z : Set G => z * {g⁻¹}) e.symm).trans (by
    rw [mul_assoc, mul_assoc, Set.singleton_mul_singleton, mul_inv_cancel,
      Set.singleton_one, mul_one])

theorem wall_cancel (h : (K : Set G) * {g} = {g} * (H : Set G)) :
    wall h ≫ wall (inverse_wall h) = 𝟙 (subgroup H) := by
  apply Subtype.ext
  change {g⁻¹} * (K : Set G) * ({g} * (H : Set G)) = (H : Set G)
  rw [mul_assoc, ← mul_assoc (K : Set G), h, mul_assoc ({g} : Set G),
    ← mul_assoc, Set.singleton_mul_singleton, inv_mul_cancel, Set.singleton_one, one_mul]
  exact idem (subgroup H).alg

/-- A group element conjugating the subgroups gives an adjoint
equivalence of algebra objects in the Morita bicategory. -/
def wallEquivalence (h : (K : Set G) * {g} = {g} * (H : Set G)) :
    Bicategory.Equivalence (subgroup H) (subgroup K) := by
  have e : wall (inverse_wall h) ≫ wall h = 𝟙 (subgroup K) := by
    have k := wall_cancel (inverse_wall h)
    simpa only [inv_inv] using k
  exact Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := wall h) (g := wall (inverse_wall h)) (eqToIso (wall_cancel h).symm) (eqToIso e)

/-- An invertible interface is a single coset. The two coset
descriptions show that its representative conjugates the subgroups. -/
theorem invertible_coset (e : Bicategory.Equivalence (subgroup H) (subgroup K)) :
    ∃ g : G, (K : Set G) * {g} = e.hom.val ∧ {g} * (H : Set G) = e.hom.val := by
  have p : e.inv.val * e.hom.val = H := congrArg Subtype.val (inverse_pair e).1
  have q : e.hom.val * e.inv.val = K := congrArg Subtype.val (inverse_pair e).2
  obtain ⟨a,ha,g,hg,u⟩ := Set.mem_mul.mp (p.symm.subset H.one_mem)
  refine ⟨g,Set.Subset.antisymm ?_ ?_,Set.Subset.antisymm ?_ ?_⟩
  · exact (Set.mul_subset_mul_left (Set.singleton_subset_iff.mpr hg)).trans e.hom.property.1.le
  · intro z hz
    exact Set.mem_mul.mpr ⟨z*a,q.subset (Set.mul_mem_mul hz ha),g,rfl,
      by rw [mul_assoc,u,mul_one]⟩
  · exact (Set.mul_subset_mul_right (Set.singleton_subset_iff.mpr hg)).trans e.hom.property.2.le
  · intro z hz
    exact Set.mem_mul.mpr ⟨g,rfl,a*z,p.subset (Set.mul_mem_mul ha hz),
      by rw [← mul_assoc,mul_eq_one_comm.mp u,one_mul]⟩

/-- Morita equivalence in the ordered powerset model detects conjugacy. -/
theorem subgroup_morita_iff (H K : Subgroup G) :
    Nonempty (Bicategory.Equivalence (subgroup H) (subgroup K)) ↔
      ∃ g : G, (K : Set G) * {g} = {g} * (H : Set G) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨g,h,k⟩ := invertible_coset e
    exact ⟨g,h.trans k.symm⟩
  · rintro ⟨g,h⟩
    exact ⟨wallEquivalence h⟩

/-- Equality of the two translates is the usual subgroup conjugation law. -/
theorem wall_iff_conjugate :
    (K : Set G) * {g} = {g} * (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = K := by
  have m : (H.map (MulAut.conj g).toMonoidHom : Set G) =
      {g} * (H : Set G) * {g⁻¹} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton g) hy) (Set.mem_singleton g⁻¹)
    · intro hx
      obtain ⟨z,hz,t,ht,rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨a,ha,u,hu,rfl⟩ := Set.mem_mul.mp hz
      change a = g at ha
      change t = g⁻¹ at ht
      subst a t
      exact ⟨u,hu,rfl⟩
  constructor
  · intro p
    apply SetLike.coe_injective
    rw [m, ← p, mul_assoc, Set.singleton_mul_singleton, mul_inv_cancel,
      Set.singleton_one, mul_one]
  · intro p
    rw [← p, m, mul_assoc, Set.singleton_mul_singleton, inv_mul_cancel,
      Set.singleton_one, mul_one]

theorem morita_iff_conjugate (H K : Subgroup G) :
    Nonempty (Bicategory.Equivalence (subgroup H) (subgroup K)) ↔
      ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  (subgroup_morita_iff H K).trans (exists_congr fun _ => wall_iff_conjugate)

/-- Conjugating the subgroup transports each condensation in the
corner center by an explicit braided equivalence. -/
def conjugateCondensation (p : H.map (MulAut.conj g).toMonoidHom = K)
    (A : Alg (subgroup H).cornerCenter) :
    let e := wallEquivalence (wall_iff_conjugate.mpr p)
    StrictBraidedEquivalence (Local.braiding A (subgroup H).centerBraiding)
      (Local.braiding
        (CondensedCenter.carry e.hom e.inv (inverse_pair e).1 (inverse_pair e).2 A)
        (subgroup K).centerBraiding) :=
  let e := wallEquivalence (wall_iff_conjugate.mpr p)
  CondensedCenter.braided e.hom e.inv (inverse_pair e).1 (inverse_pair e).2 A

end CatLib.TwoCategory.Gray.Ordered.Alg
