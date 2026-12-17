/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:21:56 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CommutantRank
public import CatLib.RepresentationTheory.Projective.Coinduction

/-! # Coset grading on projective self-intertwiners

For a normal subgroup `N`, coinduction has pieces supported on the cosets
of `N`. Right shifts preserve the relative degree of a matrix entry: the
entry from coset `s` to coset `r` has degree `r * s⁻¹`. Keeping entries of a
fixed degree therefore preserves the commutant.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Clifford

open Module
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
  {N : Subgroup G} [N.Normal] {ψ : G → G → kˣ} {ρ : N → End k M}
  {hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ)}

local notation "W" => coinduced ψ ρ
local notation "π" => QuotientGroup.mk' N
local notation "R" => coinducedShift ρ hc
local notation "B" => commutant (R)

/-- The ring structure inherited from endomorphisms, with the module
over the coinduced space made explicit for type class inference. -/
@[instance_reducible] def commutantRing : Ring (B) :=
  @Subalgebra.toRing k (End k (W)) _ _ _ _

/-- Projection onto functions supported on one coset. -/
def cut (q : G ⧸ N) : End k (W) where
  toFun f := ⟨fun x => if π x = q then f.val x else 0, by
    intro a x
    have e : π (a*x) = π x := by rw [map_mul, show π (a:G) = 1 from (QuotientGroup.eq_one_iff _).mpr a.property, one_mul]
    dsimp only
    rw [e]
    split
    · exact f.property a x
    · simp⟩
  map_add' := by intro f g; ext x; simp [ite_add_zero]
  map_smul' := by intro c f; ext x; simp

@[simp] theorem cut_apply (q : G ⧸ N) (f : W) (x : G) :
    (cut q f).val x = if π x = q then f.val x else 0 := rfl

theorem cut_cut (a b : G ⧸ N) (f : W) :
    cut a (cut b f) = if a = b then cut a f else 0 := by
  ext x
  split
  · simp only [cut_apply]; split_ifs <;> first | rfl | grind
  · change (if π x = a then (if π x = b then f.val x else 0) else 0) = (0 : M)
    split_ifs <;> first | rfl | grind

theorem cut_total [Fintype (G ⧸ N)] (f : W) : ∑ q, cut q f = f := by
  ext x
  simp [Finset.sum_apply]

theorem cut_shift (q : G ⧸ N) (g : G) (f : W) :
    cut q (R g f) = R g (cut (q * π g) f) := by
  ext x
  simp [coinducedShift, cut_apply, map_mul]

/-- A degree-`q` self-intertwiner sends the coset `s` to `q*s`. -/
def grade (q : G ⧸ N) (A : B) : Prop :=
  ∀ (s : G ⧸ N) (f : W), cut s (A.val f) = A.val (cut (q⁻¹ * s) f)

/-- Extract all entries of fixed relative degree. -/
def part (q : G ⧸ N) : End k (B) where
  toFun A := ⟨{
    toFun := fun f => ⟨fun x => (A.val (cut (q⁻¹ * π x) f)).val x, by
      intro a x
      have e : π (a*x) = π x := by rw [map_mul, show π (a:G) = 1 from (QuotientGroup.eq_one_iff _).mpr a.property, one_mul]
      dsimp only
      rw [e]
      exact (A.val _).property a x⟩
    map_add' := by intro f g; ext x; simp
    map_smul' := by intro c f; ext x; simp }, by
      apply mem_commutant.mpr
      intro g f
      ext x
      change (ψ x g : k) • (A.val (cut (q⁻¹ * π (x*g)) f)).val (x*g) =
        (A.val (cut (q⁻¹ * π x) (R g f))).val x
      rw [cut_shift, ← mem_commutant.mp A.property, map_mul, mul_assoc]
      rfl⟩
  map_add' := by intro A D; rfl
  map_smul' := by intro c A; rfl

theorem part_apply (q : G ⧸ N) (A : B) (f : W) (x : G) :
    ((part q A).val f).val x = (A.val (cut (q⁻¹ * π x) f)).val x := rfl

theorem part_mem (q : G ⧸ N) (A : B) : grade q (part q A) := by
  intro s f
  ext x
  simp only [cut_apply, part_apply, cut_cut, mul_right_inj]
  split <;> simp_all

theorem part_total [Fintype (G ⧸ N)] (A : B) : ∑ q, part q A = A := by
  apply Subtype.ext
  change (B).val (∑ q, part q A) = A.val
  rw [map_sum]
  ext f x
  simp only [Subalgebra.val_apply, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, part_apply]
  let e := (Equiv.inv (G ⧸ N)).trans (Equiv.mulRight (π x))
  refine (Equiv.sum_comp e (fun q => (A.val (cut q f)).val x)).trans ?_
  rw [← Finset.sum_apply, ← Submodule.coe_sum, ← map_sum, cut_total]

theorem part_grade {i : G ⧸ N} {A : B} (h : grade i A) (j : G ⧸ N) :
    part j A = if i = j then A else 0 := by
  apply Subtype.ext
  ext f x
  rw [part_apply]
  have e := h (i * (j⁻¹ * π x)) f
  rw [inv_mul_cancel_left] at e
  rw [← e, cut_apply]
  have iff : π x = i * (j⁻¹ * π x) ↔ i = j := by
    rw [← mul_assoc]
    exact ⟨fun e => mul_inv_eq_one.mp (mul_right_cancel (e.symm.trans (one_mul _).symm)),
      fun e => by rw [e, mul_inv_cancel, one_mul]⟩
  simp only [iff]
  split <;> rfl

theorem grade_mul {i j : G ⧸ N} {A D : B} (h : grade i A) (l : grade j D) :
    grade (i*j) (A*D) := by
  intro s f
  change cut s (A.val (D.val f)) = A.val (D.val _)
  rw [h, l, mul_inv_rev, mul_assoc]

end CatLib.ProjectiveRep.Clifford
