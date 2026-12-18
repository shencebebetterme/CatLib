/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:50:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorPrime
public import CatLib.FusionCategory.Frobenius.ResidueDegreeTest

/-! # Closing the projected rows under products in the fusion ring

L and U are lower and upper bounds on the unknown support. The test
can use any subcategory orbit meeting L or containing an entire orbit
of some positive adjoint stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
variable {V U L : Set (SimpleClass C)} {l : ℕ}

theorem Relation.restrict {r : I → ℤ} (hr : Relation U r) (sub : V ⊆ U) :
    Relation V r := by
  induction hr with
  | missing i h => exact .missing i (mt (@sub i) h)
  | dual i => exact .dual i
  | comm i j => exact .comm i j
  | projector S x => exact .projector S x
  | zero => exact .zero
  | add _ _ a b => exact .add a b
  | smul n _ a => exact .smul n a
  | left i _ a => exact .left i a
  | right i _ a => exact .right i a

def Hit (L O : Set I) : Prop :=
  (∃ i ∈ O, i ∈ L) ∨ ∃ n x, piece C (n+1) x ⊆ O

inductive ProjectedIdeal (L U : Set I) : (I → ℤ) → Prop where
  | missing (a : I) (out : a ∉ U) : ProjectedIdeal L U (single a)
  | project (S : ClosedSimpleClasses ℂ C) (i : I) (hit : Hit L (orbit (B) S.mem i))
      {r} (rel : Relation U r) (supp : ∀ j ∈ U, r j ≠ 0 → j ∈ orbit (B) S.mem i) :
      ProjectedIdeal L U (projectRow S i r)
  | add {r s} (hr : ProjectedIdeal L U r) (hs : ProjectedIdeal L U s) :
      ProjectedIdeal L U (r+s)
  | smul (m : ℤ) {r} (hr : ProjectedIdeal L U r) : ProjectedIdeal L U (m • r)
  | left (a : I) {r} (hr : ProjectedIdeal L U r) :
      ProjectedIdeal L U (∑ i, r i • product a i)
  | right (a : I) {r} (hr : ProjectedIdeal L U r) :
      ProjectedIdeal L U (∑ i, r i • product i a)

theorem ProjectedIdeal.column (S : ClosedSimpleClasses ℂ C) (i j : I)
    (hit : Hit L (orbit (B) S.mem i)) (out : j ∉ U) :
    ProjectedIdeal L U (fun a => if S.mem a then (N a.rep i.rep j.rep : ℤ) else 0) := by
  have e := ProjectedIdeal.project S i hit (Relation.missing j out) (by
    intro k hk nz
    exfalso
    exact nz (by simp [single,show k ≠ j from fun eq => out (eq ▸ hk)]))
  have eq : projectRow S i (single j) =
      (fun a => if S.mem a then (N a.rep i.rep j.rep : ℤ) else 0) := by
    funext a
    simp [projectRow,single,Pi.single_apply,ite_mul]
  exact eq ▸ e

theorem Test.projected_zero {F : Type} [Field F] {χ : I → F} (t : Test V l)
    (c : ResidueCharacter V χ) (h : ProjectedResidue V χ)
    (lower : L ⊆ V) (upper : V ⊆ U) (r : I → ℤ) (hr : ProjectedIdeal L U r) :
    value χ r = 0 := by
  have pair (a i : I) : value χ (product a i) = χ a * χ i := by
    simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast] using (c.mul a i).symm
  induction hr with
  | missing a out => rw [value_single,c.zero a (mt (@upper a) out)]
  | project S i hit rel supp =>
    apply h S i _ _ (rel.restrict upper) (fun j hj => supp j (upper hj))
    rcases hit with ⟨k,hk,hl⟩|⟨n,x,sub⟩
    · exact ⟨k,hk,lower hl⟩
    obtain ⟨k,hk,hv,_⟩ := t.meets n x
    exact ⟨k,sub hk,hv⟩
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | smul m _ a => rw [map_smul,a,smul_zero]
  | @left a r _ ih =>
    simp only [map_sum,map_smul,pair]
    simp only [zsmul_eq_mul]
    simp_rw [mul_left_comm _ (χ a)]
    rw [← mul_sum]
    change χ a * value χ r = _
    rw [ih,mul_zero]
  | @right a r _ ih =>
    simp only [map_sum,map_smul,pair]
    simp only [zsmul_eq_mul,← mul_assoc,← sum_mul]
    change value χ r * χ a = _
    rw [ih,zero_mul]

theorem Test.projected_degrees (t : Test V l) (field : Residue.ProjectedField V l)
    (lower : L ⊆ V) (upper : V ⊆ U) : DegreeSequence U l (ProjectedIdeal L U) := by
  obtain ⟨F,f,fin,ch,χ,c,h⟩ := field
  exact (t.degree_sequence_of c (t.projected_zero c h lower upper)).mono upper

end PrimeOrbit
end CatLib.Frobenius.Tower
