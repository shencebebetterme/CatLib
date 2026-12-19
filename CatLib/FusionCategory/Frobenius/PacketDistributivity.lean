/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:42:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTriangleBound

/-! # Distributivity and averaging for three omitted motions -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]



variable (M : S → End ℂ W) {a c d : S}

private theorem restrict_left (x : W) (h : x ∈ bridges M p q 0 a c)
    (fix : x ∈ LinearMap.ker (M c - 1)) : x ∈ bridges M p q 0 a a := by
  simp only [bridges,Submodule.mem_iInf] at h ⊢
  intro j hj ja _
  by_cases e : j = c
  · exact e.symm ▸ fix
  exact h j hj ja e

private theorem restrict_right (x : W) (h : x ∈ bridges M p q 0 c d)
    (fix : x ∈ LinearMap.ker (M c - 1)) : x ∈ bridges M p q 0 d d := by
  simp only [bridges,Submodule.mem_iInf] at h ⊢
  intro j hj jd _
  by_cases e : j = c
  · exact e.symm ▸ fix
  exact h j hj e jd

def Distributes (K X Y : Submodule ℂ W) : Prop :=
  K ⊓ (X ⊔ Y) ≤ (K ⊓ X) ⊔ (K ⊓ Y)

theorem triangle_collapse (hc : c ∈ active p q) (ca : c ≠ a) (cd : c ≠ d)
    (h : Distributes (LinearMap.ker (M c - 1)) (bridges M p q 0 a c) (bridges M p q 0 c d)) :
    bridges M p q 1 a d ≤ shifts M p q a d := by
  intro v hv
  rw [bridges,Submodule.mem_inf] at hv
  have fix := hv.1
  simp only [bridges,Submodule.mem_iInf] at fix
  have sum := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv.2 c) hc
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (h ⟨fix c hc ca cd,sum⟩)
  exact Submodule.mem_sup.mpr ⟨x,restrict_left M x hx.2 hx.1,y,restrict_right M y hy.2 hy.1,e⟩

/-- Two invariant subspaces distribute over the fixed space of any
finite-order operator, via its averaging projection. -/
theorem fixed_distributes (A : End ℂ W) (period : A ^ r = 1) (hr : 0 < r)
    (X Y : Submodule ℂ W) (left : ∀ v ∈ X, A v ∈ X) (right : ∀ v ∈ Y, A v ∈ Y) :
    Distributes (LinearMap.ker (A - 1)) X Y := by
  let P := (r : ℂ)⁻¹ • ∑ i ∈ Finset.range r, A ^ i
  have eval (v : W) : P v = (r : ℂ)⁻¹ • ∑ i ∈ Finset.range r, (A ^ i) v := by
    simp only [P,LinearMap.smul_apply,LinearMap.sum_apply]
  have land (Z : Submodule ℂ W) (keep : ∀ v ∈ Z, A v ∈ Z) (v : W) (hv : v ∈ Z) :
      P v ∈ LinearMap.ker (A - 1) ⊓ Z := by
    rw [eval]
    constructor
    · have h := Finset.sum_range_sub (fun i => (A ^ i) v) r
      rw [Finset.sum_sub_distrib,period,pow_zero,sub_self,sub_eq_zero] at h
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply,End.one_apply,map_smul,map_sum]
      simp only [← End.mul_apply,← pow_succ',h,sub_self]
    apply Z.smul_mem
    apply Z.sum_mem
    intro i hi
    clear hi
    induction i with
    | zero => simpa using hv
    | succ i ih => rw [pow_succ',End.mul_apply]; exact keep _ ih
  rintro v ⟨hv,hs⟩
  have f : A v = v := sub_eq_zero.mp hv
  have fp (i : ℕ) : (A ^ i) v = v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',End.mul_apply,ih,f]
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp hs
  refine Submodule.mem_sup.mpr ⟨_,land X left x hx,_,land Y right y hy,?_⟩
  rw [← map_add,e,eval]
  simp only [fp,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr.ne' : (r : ℂ) ≠ 0)]

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (ha : a ∈ active p q) (hd : d ∈ active p q) (ad : a ≠ d)
    (hc : c ∈ active p q) (ca : c ≠ a) (cd : c ≠ d)
    (U : Subrepresentation (part B (packet (n := n) r p q))) (atom : IsAtom U)
local notation "R" => matrices B p q U

include ok size hr irr pq ha hd ad hc ca cd atom

theorem detect_distributive
    (h : Distributes (LinearMap.ker (R c - 1)) (bridges R p q 0 a c) (bridges R p q 0 c d)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B :=
  detect_triangle ok size hr irr pq ha hd ad U atom 1 (triangle_collapse R hc ca cd h)

/-- On one simple packet constituent it suffices that one motion preserve
two of the spaces obtained by deleting it and one other motion. -/
theorem detect_two_stable
    (left : ∀ v ∈ bridges R p q 0 a c, R c v ∈ bridges R p q 0 a c)
    (right : ∀ v ∈ bridges R p q 0 c d, R c v ∈ bridges R p q 0 c d) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  have per : (D c)^r = 1 := by
    unfold packetStep
    have comm : Commute (bothEnds n r c p) (bothEnds n r c q) :=
      commute_of_separated ok (by unfold Separated; grind)
    rw [comm.inv_right.mul_pow,inv_pow,both_period ok,both_period ok,inv_one,mul_one]
  let g : N := ⟨D c,motion_mem c⟩
  have pg : g^r = 1 := Subtype.ext per
  have power : R c ^ r = 1 := by
    change U.toRepresentation g ^ r = 1
    rw [← map_pow,pg,map_one]
  exact detect_distributive ok size hr irr pq ha hd ad hc ca cd U atom
    (fixed_distributes _ power hr _ _ left right)

end CatLib.Frobenius.External.Chord.PacketTest
