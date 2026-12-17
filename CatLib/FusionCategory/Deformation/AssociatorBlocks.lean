/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:35:44 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorGauge

/-! # Recoupling equations in blocks

A path with intermediate label `x` has two multiplicity slots. Projecting
onto its allowed slots expresses support as `P F Q = F`. In these coordinates
the inverse equations are `∑ᵧ Fₓᵧ Gᵧₓ' = δₓₓ' Pₓ` and their column analogue.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix Slots
open scoped Kronecker

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (R : Type) [CommRing R]

/-- Left path projection, supported on `a b → x` and `x c → d`. -/
def leftMask (a b c d x : I) := N.mask R a b x ⊗ₖ N.mask R x c d

/-- Right path projection, supported on `b c → y` and `a y → d`. -/
def rightMask (a b c d y : I) := N.mask R b c y ⊗ₖ N.mask R a y d

omit [Fintype I] [Fintype M] in
theorem leftMask_eq (a b c d x : I) :
    N.leftMask R a b c d x =
      diagonal fun i => if N.leftValid a b c d (x,i) then 1 else 0 := by
  simp [leftMask,mask,diagonal_kronecker_diagonal,leftValid,ite_and]
  intro i j
  split_ifs <;> rfl

omit [Fintype I] [Fintype M] in
theorem rightMask_eq (a b c d y : I) :
    N.rightMask R a b c d y =
      diagonal fun i => if N.rightValid a b c d (y,i) then 1 else 0 := by
  simp [rightMask,mask,diagonal_kronecker_diagonal,rightValid,ite_and]
  intro i j
  split_ifs <;> rfl

variable {R}

/-- The complete system of associator equations expressed in blocks. -/
structure BlockEquations (F G : Blocks I M R) : Prop where
  supportF (a b c d x y : I) :
    N.leftMask R a b c d x * F a b c d x y * N.rightMask R a b c d y = F a b c d x y
  supportG (a b c d x y : I) :
    N.rightMask R a b c d y * G a b c d x y * N.leftMask R a b c d x = G a b c d x y
  rows (a b c d x z : I) : ∑ y, F a b c d x y * G a b c d z y =
    if x = z then N.leftMask R a b c d x else 0
  columns (a b c d y z : I) : ∑ x, G a b c d x y * F a b c d x z =
    if y = z then N.rightMask R a b c d y else 0
  triangle (a b d : I) : F a N.unit b d a b = N.leftMask R a N.unit b d a
  pentagon : BlockPentagon F

variable {N} {F G : Blocks I M R}

omit [Fintype I] [DecidableEq I] in
theorem Slots.support_iff (p q : M × M → Bool) (A : SlotPair M R) :
    (diagonal (fun i => if p i then 1 else 0) * A *
      diagonal (fun j => if q j then 1 else 0) = A) ↔
    ∀ i j, A i j ≠ 0 → p i ∧ q j := by
  constructor
  · intro h i j ne
    have e := congrArg (fun B : SlotPair M R => B i j) h
    simp only [mul_diagonal,diagonal_mul] at e
    split_ifs at e <;> simp_all
  · intro h
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases e : A i j = 0
    · simp [e]
    · simp [(h i j e).1,(h i j e).2]

theorem Recoupling.blockEquations (A : N.Recoupling R) :
    N.BlockEquations A.forward A.backward where
  supportF a b c d x y := by
    rw [leftMask_eq,rightMask_eq,support_iff]
    exact fun i j => A.supportF a b c d (x,i) (y,j)
  supportG a b c d x y := by
    rw [leftMask_eq,rightMask_eq,support_iff]
    exact fun j i h => (A.supportG a b c d (x,i) (y,j) h).symm
  rows a b c d x z := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.mul_apply,forward,backward,of_apply]
    have h := A.rows a b c d (x,i) (z,j)
    simp only [Path,Fintype.sum_prod_type] at h ⊢
    rw [h,leftMask_eq]
    by_cases eq : x = z <;> simp [eq,diagonal_apply,ite_and]
  columns a b c d y z := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.mul_apply,forward,backward,of_apply]
    have h := A.columns a b c d (y,i) (z,j)
    simp only [Path,Fintype.sum_prod_type] at h ⊢
    rw [h,rightMask_eq]
    by_cases eq : y = z <;> simp [eq,diagonal_apply,ite_and]
  triangle a b d := by
    rw [leftMask_eq]
    ext ⟨i,j⟩ t
    simp only [forward,of_apply,diagonal_apply]
    by_cases h : N.leftValid a N.unit b d (a,i,j)
    · simp only [leftValid,Bool.and_eq_true,unit_right,decide_eq_true_eq] at h
      obtain ⟨⟨_,rfl⟩,hj⟩ := h
      rw [A.triangle a b d j hj]
      simp [leftValid,unit_right,hj,eq_comm]
    · have hz : A.F a N.unit b d (a,i,j) (b,t) = 0 :=
        not_ne_iff.mp fun ne => h (A.supportF _ _ _ _ _ _ ne).1
      simp [hz,h]
  pentagon := A.blockPentagon


/-- Assemble a recoupling from matrix equations, with the orientation of
the reverse blocks transposed back to the convention for `G`. -/
def BlockEquations.assemble (h : N.BlockEquations F G) : N.Recoupling R where
  F a b c d p q := F a b c d p.1 q.1 p.2 q.2
  G a b c d p q := G a b c d p.1 q.1 q.2 p.2
  supportF a b c d p q := by
    have hf := h.supportF a b c d p.1 q.1
    rw [leftMask_eq,rightMask_eq,support_iff] at hf
    exact hf p.2 q.2
  supportG a b c d p q ne := by
    have hg := h.supportG a b c d p.1 q.1
    rw [leftMask_eq,rightMask_eq,support_iff] at hg
    exact (hg q.2 p.2 ne).symm
  rows a b c d p q := by
    obtain ⟨x,i⟩ := p
    obtain ⟨z,j⟩ := q
    have e := congrArg (fun A : SlotPair M R => A i j) (h.rows a b c d x z)
    by_cases eq : x = z <;> simpa [eq,Matrix.sum_apply,Matrix.mul_apply,Path,Fintype.sum_prod_type,
      leftMask_eq,diagonal_apply,ite_and] using e
  columns a b c d p q := by
    obtain ⟨y,i⟩ := p
    obtain ⟨z,j⟩ := q
    have e := congrArg (fun A : SlotPair M R => A i j) (h.columns a b c d y z)
    by_cases eq : y = z <;> simpa [eq,Matrix.sum_apply,Matrix.mul_apply,Path,Fintype.sum_prod_type,
      rightMask_eq,diagonal_apply,ite_and] using e
  triangle a b d i hi q := by
    obtain ⟨y,t⟩ := q
    change F a N.unit b d a y (N.unitSlot,i) t = _
    by_cases e : y = b
    · subst y
      rw [h.triangle,leftMask_eq]
      by_cases ht : t = (N.unitSlot,i)
      · subst t
        simp [leftValid,unit_right,hi]
      · simp [ht,Ne.symm ht]
    · have hf := h.supportF a N.unit b d a y
      rw [leftMask_eq,rightMask_eq,support_iff] at hf
      have hz : F a N.unit b d a y (N.unitSlot,i) t = 0 := by
        by_contra ne
        have hv := (hf _ _ ne).2
        simp [rightValid,unit_left,Ne.symm e] at hv
      simp [hz,e]
  pentagon a b c d e x p z t i j k l m n := by
    have eq := congrArg (fun A : SlotTriple M R => A (i,j,k) (l,m,n))
      (h.pentagon a b c d e x p z t)
    simpa only [Path,Fintype.sum_prod_type,Matrix.sum_apply,long_apply,short_apply] using eq

@[simp] theorem BlockEquations.assemble_forward (h : N.BlockEquations F G) :
    h.assemble.forward = F := rfl

@[simp] theorem BlockEquations.assemble_backward (h : N.BlockEquations F G) :
    h.assemble.backward = G := rfl


/-- Blocks determine a recoupling, including its chosen inverse. -/
theorem Recoupling.ext_blocks {A B : N.Recoupling R}
    (f : A.forward = B.forward) (g : A.backward = B.backward) : A = B := by
  have hf : A.F = B.F := by
    funext a b c d p q
    exact congrArg (fun D : Blocks I M R => D a b c d p.1 q.1 p.2 q.2) f
  have hg : A.G = B.G := by
    funext a b c d p q
    exact congrArg (fun D : Blocks I M R => D a b c d p.1 q.1 q.2 p.2) g
  cases A
  cases B
  congr

namespace Slots
variable {A : Type} [Monoid A] {s t : Aˣ} {P Q X : A}

/-- Transporting a map between the images of commuting projectors
preserves the support equation `P X Q = X`. -/
theorem changeBasis_support (hp : Commute s.val P) (hq : Commute t.val Q)
    (h : P * X * Q = X) : P * changeBasis s t X * Q = changeBasis s t X := by
  rw [← changeBasis_fix s P hp,← changeBasis_fix t Q hq,
    changeBasis_comp,changeBasis_comp,h]

omit [Fintype I] [DecidableEq I] in
theorem changeBasis_sum {ι : Type} [Fintype ι] (s t : (SlotPair M R)ˣ)
    (X : ι → SlotPair M R) :
    ∑ i, changeBasis s t (X i) = changeBasis s t (∑ i, X i) := by
  simp [changeBasis,Finset.mul_sum,Finset.sum_mul]

end Slots

variable (u : N.VertexGauge R)

omit [Fintype I] in
theorem leftGauge_comm (a b c d x : I) :
    Commute (N.leftGauge R a b c d x u).val (N.leftMask R a b c d x) := by
  show ((N.vertexAction R a b x u).val ⊗ₖ (N.vertexAction R x c d u).val) * _ =
    _ * ((N.vertexAction R a b x u).val ⊗ₖ (N.vertexAction R x c d u).val)
  rw [leftMask,← mul_kronecker_mul,← mul_kronecker_mul,
    (vertex_comm u a b x).eq,(vertex_comm u x c d).eq]

omit [Fintype I] in
theorem rightGauge_comm (a b c d y : I) :
    Commute (N.rightGauge R a b c d y u).val (N.rightMask R a b c d y) := by
  show ((N.vertexAction R b c y u).val ⊗ₖ (N.vertexAction R a y d u).val) * _ =
    _ * ((N.vertexAction R b c y u).val ⊗ₖ (N.vertexAction R a y d u).val)
  rw [rightMask,← mul_kronecker_mul,← mul_kronecker_mul,
    (vertex_comm u b c y).eq,(vertex_comm u a y d).eq]

/-- The normalized gauge group preserves the full system of equations. -/
theorem BlockEquations.gauge (h : N.BlockEquations F G) :
    N.BlockEquations (gaugeForward u F) (gaugeBackward u G) where
  supportF a b c d x y := changeBasis_support (leftGauge_comm u a b c d x)
    (rightGauge_comm u a b c d y) (h.supportF a b c d x y)
  supportG a b c d x y := changeBasis_support (rightGauge_comm u a b c d y)
    (leftGauge_comm u a b c d x) (h.supportG a b c d x y)
  rows a b c d x z := by
    simp only [gaugeForward,gaugeBackward,changeBasis_comp,changeBasis_sum,h.rows]
    by_cases e : x = z
    · subst z
      simp only [ite_true,changeBasis_fix _ _ (leftGauge_comm u a b c d x)]
    · simp [e,changeBasis]
  columns a b c d y z := by
    simp only [gaugeForward,gaugeBackward,changeBasis_comp,changeBasis_sum,h.columns]
    by_cases e : y = z
    · subst z
      simp only [ite_true,changeBasis_fix _ _ (rightGauge_comm u a b c d y)]
    · simp [e,changeBasis]
  triangle a b d := by
    rw [gaugeForward,h.triangle,← gauge_triangle]
    exact changeBasis_fix _ _ (leftGauge_comm u a N.unit b d a)
  pentagon := h.pentagon.gauge u

/-- Basis change of the recoupling `F ↦ Uₗ F Uᵣ⁻¹`, `G ↦ Uᵣ G Uₗ⁻¹`. -/
instance vertexGaugeAction : MulAction (N.VertexGauge R) (N.Recoupling R) where
  smul g A := (A.blockEquations.gauge g).assemble
  one_smul A := by
    apply Recoupling.ext_blocks
    · change gaugeForward (1 : N.VertexGauge R) A.forward = A.forward
      funext a b c d x y
      simp [gaugeForward]
    · change gaugeBackward (1 : N.VertexGauge R) A.backward = A.backward
      funext a b c d x y
      simp [gaugeBackward]
  mul_smul g h A := by
    apply Recoupling.ext_blocks
    · change gaugeForward (g * h) A.forward = gaugeForward g (gaugeForward h A.forward)
      funext a b c d x y
      simp [gaugeForward,changeBasis_mul]
    · change gaugeBackward (g * h) A.backward = gaugeBackward g (gaugeBackward h A.backward)
      funext a b c d x y
      simp [gaugeBackward,changeBasis_mul]

@[simp] theorem Recoupling.smul_forward (A : N.Recoupling R) :
    (u • A).forward = gaugeForward u A.forward := rfl

@[simp] theorem Recoupling.smul_backward (A : N.Recoupling R) :
    (u • A).backward = gaugeBackward u A.backward := rfl

end CatLib.FusionMultiplicity.Rules
