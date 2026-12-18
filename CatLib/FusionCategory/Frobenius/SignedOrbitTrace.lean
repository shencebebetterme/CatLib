/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:52:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitProjector
public import CatLib.FusionCategory.Sphericalization.BalancedSignSector
public import CatLib.FusionCategory.TensorClosedSimples

/-! # Descent of the orbit trace through sphericalization

Lift the entire acting subcategory, including both choices of sign.
Both lifts of the target simple contribute the same signed diagonal.
The factor two cancels over the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

open scoped CatLib.BalancedCover.Cover
namespace OrbitProjector
local notation "L" => simpleClasses C
local notation "J" => SimpleClass (Cover C)
local notation "A" => fusionBasedRingData (C := Cover C) ℂ
local notation "N" => fusionMultiplicity ℂ
local notation "δ" => fun i : SimpleClass (Cover C) => pivotalDimension ℂ (coverPivotal C) (SimpleClass.rep i)
variable (S : ClosedSimpleClasses ℂ C)

private theorem coeff (a b c : Bool) (i j k : I) :
    N (L (a,i)).rep (L (b,j)).rep (L (c,k)).rep = signMultiplicity C (a ^^ b ^^ c) i j k := by
  rw [fusionMultiplicity_congr ℂ (signedObjectIso C a i) (signedObjectIso C b j)
    (signedObjectIso C c k),cover_multiplicity]

private theorem forget_coeff {a b c : Bool} {i j k : I}
    (h : N (L (a,i)).rep (L (b,j)).rep (L (c,k)).rep ≠ 0) :
    N i.rep j.rep k.rep ≠ 0 := by
  rw [coeff] at h
  rw [← signMultiplicity_add]
  cases e : a ^^ b ^^ c <;> rw [e] at h <;> omega

private theorem dim (b : Bool) (i : I) :
    δ (L (b,i)) = SphericalCover.signScalar b * d i := by
  let j := BalancedCover.comparison (C := C)
  have eq : δ (L (b,i)) =
      pivotalDimension ℂ (coverPivotal C) (SphericalCover.uniform j b i.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm
      (pivotalDimension_iso _ (SphericalCover.signedRepIso j b i))
  rw [eq,coverPivotal_dimension,SphericalCover.uniform_component]
  exact map_smul (quantumDimensionLinear ℂ _) _ _

variable [Fintype (SimpleClass (Cover C))]

def lifted : ClosedSimpleClasses ℂ (Cover C) :=
  ClosedSimpleClasses.ofTensorClosed ℂ (fun i => S.mem ((L).symm i).2) (by
    have u : L (false,fusionUnitClass ℂ) = fusionUnitClass ℂ := by
      let e : (L (false,fusionUnitClass ℂ)).rep ≅ (fusionUnitClass ℂ).rep :=
        signedObjectIso C false _ ≪≫ positiveLiftUnitIso C ≪≫ (fusionUnitClassRepIso ℂ).symm
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
    rw [← u,Equiv.symm_apply_apply]
    exact S.unit) (by
    intro i j k
    obtain ⟨⟨a,i⟩,rfl⟩ := (L).surjective i
    obtain ⟨⟨b,j⟩,rfl⟩ := (L).surjective j
    obtain ⟨⟨c,k⟩,rfl⟩ := (L).surjective k
    simp only [Equiv.symm_apply_apply]
    exact fun hi hj h => S.mul i j k hi hj (forget_coeff h))

omit [Fintype (SimpleClass (Cover C))] in
theorem lifted_mem (b : Bool) (i : I) : (lifted S).mem (L (b,i)) ↔ S.mem i := by
  change S.mem ((L).symm (L (b,i))).2 ↔ _
  rw [Equiv.symm_apply_apply]

theorem lifted_orbit (x : I) (b : Bool) (i : I) :
    L (b,i) ∈ orbit (A) (lifted S).mem (L (false,x)) ↔ i ∈ orbit (B) S.mem x := by
  constructor
  · rintro ⟨j,hj,occ⟩
    obtain ⟨⟨c,a⟩,rfl⟩ := (L).surjective j
    exact ⟨a,(lifted_mem S c a).mp hj,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr
      (forget_coeff (Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ))))⟩
  rintro ⟨a,ha,occ⟩
  have nz : N a.rep x.rep i.rep ≠ 0 := Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ)
  rw [← signMultiplicity_add] at nz
  obtain ⟨c,hc⟩ : ∃ c, signMultiplicity C c a x i ≠ 0 := by
    by_contra! no
    exact nz (by rw [no,no,zero_add])
  refine ⟨L (c ^^ b,a),(lifted_mem S _ _).mpr ha,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr ?_)⟩
  rw [coeff]
  cases c <;> cases b <;> exact hc

private theorem sum_lifts (P : J → Prop) (Q : I → Prop) (f : J → ℂ) (g : I → ℂ)
    (mem : ∀ b i, P (L (b,i)) ↔ Q i)
    (eq : ∀ i, f (L (true,i)) + f (L (false,i)) = g i) :
    ∑ j ∈ univ.filter P, f j = ∑ i ∈ univ.filter Q, g i := by
  rw [sum_filter,sum_filter,← (L).sum_comp (fun j => if P j then f j else 0),
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : Q i <;> simp [mem,h,eq]

private theorem entry_lift (b : Bool) (i : I) :
    entry (coverPivotal C) (lifted S) (L (b,i)) (L (b,i)) =
      ∑ a ∈ univ.filter S.mem, (signedCoefficient C a i i : ℂ) * d a := by
  apply sum_lifts _ _ _ _ (lifted_mem S)
  intro a
  rw [coeff,coeff,dim,dim]
  cases b <;> simp [signedCoefficient,SphericalCover.signScalar] <;> ring

omit [Fintype (SimpleClass (Cover C))] in
theorem signed_trace (x : I) :
    ∑ i ∈ univ.filter (· ∈ orbit (B) S.mem x),
      ∑ a ∈ univ.filter S.mem, (signedCoefficient C a i i : ℂ) * d a =
        ∑ a ∈ univ.filter S.mem, d a ^ 2 := by
  let := SimpleClass.fintype ℂ (Cover C)
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [mul_sum,mul_sum]
  refine Eq.trans (Eq.symm ?_) ((orbit_trace (coverPivotal C) (lifted S)
    (coverPivotal_spherical C) (L (false,x))).trans ?_)
  · apply sum_lifts _ _ (fun i => entry (coverPivotal C) (lifted S) i i) _ (lifted_orbit S x)
    intro i
    rw [entry_lift,entry_lift,two_mul]
  · apply sum_lifts _ _ (fun i => δ i ^ 2) _ (lifted_mem S)
    intro i
    rw [dim,dim]
    simp [SphericalCover.signScalar,two_mul]

private theorem lifted_mass (P : J → Prop) (Q : Set I)
    (mem : ∀ b i, P (L (b,i)) ↔ i ∈ Q) :
    (∑ j ∈ univ.filter P, δ j ^ 2) = 2 * mass d Q := by
  rw [mass,mul_sum]
  apply sum_lifts _ _ (fun i => δ i ^ 2) _ mem
  intro i
  rw [dim,dim]
  simp [SphericalCover.signScalar,two_mul]

omit [Fintype (SimpleClass (Cover C))] in
/-- An individual matrix entry of the projected regular element is the
product of the two signed dimensions scaled by the same orbit factor. -/
theorem signed_product (x y : I) (hy : y ∈ orbit (B) S.mem x) :
    (∑ a ∈ univ.filter S.mem, (signedCoefficient C a x y : ℂ) * d a) *
        mass d (orbit (B) S.mem x) = mass d S.mem * d x * d y := by
  let := SimpleClass.fintype ℂ (Cover C)
  let X := L (false,x)
  let Y := L (false,y)
  let P := coverPivotal C
  let U := lifted S
  let R := orbit (A) U.mem X
  have mem : Y ∈ R := (lifted_orbit S x false y).mpr hy
  obtain ⟨c,hc⟩ := proportional P U X
  have e : entry P U X Y * δ X = entry P U X X * δ Y := by
    rw [hc Y mem,hc X (self_mem (A) (fusionBasedRingData_isFusion ℂ).2 (closed_labels U) X)]
    exact mul_right_comm ..
  have nonzero : δ X ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := X.rep) (P.iso.app X.rep)
  have eq : entry P U X Y * (∑ i ∈ univ.filter (· ∈ R), δ i ^ 2) =
      (∑ a ∈ univ.filter U.mem, δ a ^ 2) * δ X * δ Y := by
    apply mul_right_cancel₀ nonzero
    rw [mul_right_comm, e, mul_right_comm (entry P U X X), partial_mass, sq]
    ring
  have ent : entry P U X Y = ∑ a ∈ univ.filter S.mem, (signedCoefficient C a x y : ℂ) * d a := by
    apply sum_lifts _ _ _ _ (lifted_mem S)
    intro a
    unfold X Y P
    rw [coeff,coeff,dim,dim]
    simp [signedCoefficient,SphericalCover.signScalar]
    ring
  have mx := lifted_mass (C := C) (· ∈ R) (orbit (B) S.mem x) (lifted_orbit S x)
  have mu := lifted_mass (C := C) U.mem S.mem (lifted_mem S)
  rw [ent,mx,mu] at eq
  unfold X Y at eq
  rw [dim,dim] at eq
  simp only [SphericalCover.signScalar,Bool.false_eq_true,ite_false,one_mul] at eq
  linear_combination eq / 2

end OrbitProjector
end CatLib.Frobenius.Tower
