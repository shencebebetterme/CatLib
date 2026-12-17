/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:08:24 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RegularSplit
public import CatLib.RepresentationTheory.Projective.WeightOddPower
public import CatLib.RepresentationTheory.Projective.WeightOrthogonal

/-! # Commuting implementers for the coprime normalizer action

Choose a common central section of the image of P. On its moved
summand the determinant and trace tests give commuting implementers.
On its fixed summand the assertion follows by induction on |K|.
Orthogonality makes the two products commute in the original algebra.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

variable [Finite E] [FiniteDimensional k D] [Nontrivial D]

omit [Finite E] [FiniteDimensional k D] [Nontrivial D] in
theorem implements_one (w : InvariantWeight G A χ) {x : E} (hx : x ∈ G) :
    M.Implements A x 1 := by
  refine ⟨M.one_mem A, by rw [inv_one]; exact M.one_mem A, fun t ht => ?_⟩
  rw [Units.val_one, one_mul, mul_one, M.scalar ht, M.scalar (w.conj_mem hx ht),
    w.invariant hx ht]

variable {p r : ℕ} [Fact p.Prime] {x y : E}

local notation "H" => G ⊓ normalizer (P : Set E)

/-- Lift a commuting pair modulo A to commuting units of the algebra
of the elementary abelian section. Only P, x and y have to normalize K. -/
theorem exists_commuting_pair (w : InvariantWeight G A χ) (ord : (Nat.card G : k) ≠ 0)
    (ap : A ≤ P) (pg : P ≤ G) (pp : A.relIndex P = p ^ r)
    (hx : x ∈ H) (hy : y ∈ H) (comm : ⁅x,y⁆ ∈ A)
    (ak : A ≤ K) (kg : K ≤ G) (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (inter : K ⊓ P = A) (cop : ¬ p ∣ A.relIndex K) (fixed : K ⊓ H = A)
    (exp : ∀ b ∈ K, b^2 ∈ A) (pk : P ≤ normalizer (K : Set E))
    (nx : x ∈ normalizer (K : Set E)) (ny : y ∈ normalizer (K : Set E)) :
    ∃ u v : Dˣ, M.Implements K x u ∧ M.Implements K y v ∧ Commute (u : D) (v : D) := by
  induction K using WellFounded.induction (measure (fun L : Subgroup E => Nat.card L)).wf with
  | h K ih =>
  rcases ak.eq_or_lt with eq | lt
  · subst K
    exact ⟨1,1,M.implements_one w hx.1, M.implements_one w hy.1, Commute.refl _⟩
  let T := G ⊓ normalizer (K : Set E)
  have kt : K ≤ T := le_inf kg le_normalizer
  have tg : T ≤ G := inf_le_left
  have pt : P ≤ T := le_inf pg pk
  have fixed' : K ⊓ (T ⊓ normalizer (P : Set E)) = A :=
    le_antisymm ((inf_le_inf_left K (inf_le_inf_right _ tg)).trans fixed.le)
      (le_inf ak (ap.trans (le_inf pt le_normalizer)))
  obtain ⟨B,C,bk,ck,meet,join,orth,fb,fc,pb,xb,yb,xc,yc,alt⟩ :=
    (w.restrict (ak.trans kt) tg).exists_regular_split lt kt inf_le_right ab full ap pt
      inter pp cop fixed' ⟨⟨hx.1,nx⟩,hx.2⟩ ⟨⟨hy.1,ny⟩,hy.2⟩ comm
  have lo : A ≤ B := meet.ge.trans inf_le_left
  have ac : A ≤ C := meet.ge.trans inf_le_right
  have copB : ¬ p ∣ A.relIndex B := by
    intro h
    apply cop
    rw [← relIndex_mul_relIndex A B K lo bk.le]
    exact dvd_mul_of_dvd_left h _
  have intB : B ⊓ P = A :=
    le_antisymm ((inf_le_inf_right P bk.le).trans inter.le) (le_inf lo ap)
  have fixB : B ⊓ H = A :=
    le_antisymm ((inf_le_inf_right _ bk.le).trans fixed.le) (le_inf lo (ap.trans (le_inf pg le_normalizer)))
  obtain ⟨u,v,i,j,e⟩ := ih B (Subgroup.card_lt_of_lt bk) lo (bk.le.trans kg)
    ((commutator_mono bk.le bk.le).trans ab) fb intB copB fixB
    (fun b hb => exp b (bk.le hb)) pb xb yb
  obtain ⟨a,ia⟩ := M.exists_implementer ac (ck.trans kg) fc ord hx.1 xc
  obtain ⟨b,ib⟩ := M.exists_implementer ac (ck.trans kg) fc ord hy.1 yc
  have moved := ia.commute_of_regular_alternative ib w ac (ck.trans kg) fc ord
    (fun t ht => exp t (ck ht)) hx.1 hy.1 xc yc comm alt
  refine ⟨u*a, v*b, M.implements_orthogonal kg ab bk.le ck orth join xb xc i ia,
    M.implements_orthogonal kg ab bk.le ck orth join yb yc j ib, ?_⟩
  exact (e.mul_right (M.commute_orthogonal kg ab bk.le ck orth i.mem ib.mem)).mul_left
    ((M.commute_orthogonal kg ab bk.le ck orth j.mem ia.mem).symm.mul_right moved)

/-- The choice of implementer can be made before choosing y. -/
theorem commute_implementer (w : InvariantWeight G A χ) (ord : (Nat.card G : k) ≠ 0)
    (ap : A ≤ P) (pg : P ≤ G) (pp : A.relIndex P = p ^ r)
    (hx : x ∈ H) (hy : y ∈ H) (comm : ⁅y,x⁆ ∈ A)
    (ak : A ≤ K) (kg : K ≤ G) (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (inter : K ⊓ P = A) (cop : ¬ p ∣ A.relIndex K) (fixed : K ⊓ H = A)
    (exp : ∀ b ∈ K, b^2 ∈ A) (nk : G ≤ normalizer (K : Set E))
    {z : Dˣ} (impl : M.Implements K x z) : Commute (M.ρ y) (z : D) := by
  have rev : ⁅x,y⁆ ∈ A := by rw [← commutatorElement_inv]; exact A.inv_mem comm
  obtain ⟨u,v,i,j,e⟩ := M.exists_commuting_pair w ord ap pg pp hx hy rev ak kg ab full inter
    cop fixed exp (pg.trans nk) (nk hx.1) (nk hy.1)
  obtain ⟨c, eq⟩ := impl.scalar i kg full ord
  have same : M.ρ y * u * M.ρ y⁻¹ = (u : D) := by
    apply v.isUnit.mul_left_inj.mp
    rw [← j.on_space hy.1 kg i.mem, e.eq]
  show M.ρ y * z = (z : D) * M.ρ y
  rw [eq, mul_smul_comm, smul_mul_assoc]
  have h := congrArg (fun a => a * M.ρ y) same
  rw [show M.ρ y * (u : D) = u * M.ρ y by
    simpa only [mul_assoc, M.inv_mul hy.1, mul_one] using h]

end WeightModel
end CatLib.ProjectiveRep
