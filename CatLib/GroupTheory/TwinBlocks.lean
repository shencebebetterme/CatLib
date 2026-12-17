/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:01:46 +08:00
-/
module

public import CatLib.GroupTheory.EtaleTransfer
public import Mathlib.GroupTheory.Index

/-! # Changing the chosen block of a condensable algebra

In Gai, Schäfer-Nameki and Warman, *Twin Algebras*, Lemmas II.4–II.5
and Proposition II.11, the choice of a primitive idempotent and of bases
on its lines is implicit. Here xH marks a block. Its multiplication is
Γ_x(a,b) γ(x⁻¹ax,x⁻¹bx), and r_t on the block has the scalar below.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open scoped Classical
variable {G U : Type*} [Group G] [CommGroup U] {ω : G → G → G → U}
    (P D : TwistedEtaleDatum ω) {a b x y t : G}

/-- The stabilizer xHx⁻¹ of the block xH. -/
def stabilizerAt (x : G) : Subgroup G := P.H.comap (rightConjugation x).toMonoidHom

/-- The support xFx⁻¹ of the block xH. -/
def supportAt (x : G) : Subgroup G := P.F.comap (rightConjugation x).toMonoidHom

@[simp] theorem mem_stabilizerAt : t ∈ P.stabilizerAt x ↔ rightConjugation x t ∈ P.H := Iff.rfl
@[simp] theorem mem_supportAt : a ∈ P.supportAt x ↔ P.active a x := Iff.rfl

@[simp] theorem stabilizerAt_one : P.stabilizerAt 1 = P.H := by
  ext; simp [rightConjugation]
@[simp] theorem supportAt_one : P.supportAt 1 = P.F := by
  ext; simp [active,rightConjugation]

theorem card_conjugate (S : Subgroup G) (x : G) :
    Nat.card (S.comap (rightConjugation x).toMonoidHom) = Nat.card S := by
  let e := rightConjugation x
  exact Nat.card_congr (show (S.comap e.toMonoidHom) ≃ S from
    ⟨fun a => ⟨e a,a.property⟩,fun b => ⟨e.symm b,show e (e.symm b) ∈ S by simp⟩,
      fun a => Subtype.ext (e.symm_apply_apply a),fun b => Subtype.ext (e.apply_symm_apply b)⟩)

@[simp] theorem card_stabilizerAt (x : G) : Nat.card (P.stabilizerAt x) = Nat.card P.H :=
  card_conjugate P.H x
@[simp] theorem card_supportAt (x : G) : Nat.card (P.supportAt x) = Nat.card P.F :=
  card_conjugate P.F x

theorem supportAt_le (x : G) : P.supportAt x ≤ P.stabilizerAt x := fun _ h => P.le h

theorem active_one (x : G) : P.active 1 x := by simp [active]
theorem active_identity (a : G) : P.active a 1 ↔ a ∈ P.F := by simp [active,rightConjugation]

theorem conjugate_active (ha : P.active a x) (ht : t ∈ P.stabilizerAt x) :
    P.active (rightConjugation t a) x := by
  unfold active
  rw [← rightConjugation_mul_apply,show t*x=x*rightConjugation x t by simp [rightConjugation,mul_assoc]]
  exact (P.active_mul_iff a x (P.mem_stabilizerAt.mp ht)).mpr ha

/-- On the block xH stabilized by t, r_t acts by
θ_a(t,x) R(x⁻¹tx,x⁻¹ax) / θ_a(x,x⁻¹tx). -/
def blockAction (a t x : G) : U :=
  doubleTheta ω a t x * P.transition a x (rightConjugation x t)

theorem blockAction_identity (n : IsNormalizedAssociator ω) (a t : G) :
    P.blockAction a t 1 = P.transportCoeff t a := by
  simp [blockAction,transition,doubleTheta,n.left,n.right,n.middle,rightConjugation]

theorem blockProduct_at_one (n : IsNormalizedAssociator ω) (a b : G) :
    P.blockProduct a b 1 = P.mulCoeff a b := by
  simp [blockProduct,conjugationCochain,n.left,n.right,n.middle,rightConjugation]

/-- A change of bases e_a ↦ c(a)e'_a respects the two block products. -/
def MatchesProduct (x y : G) (c : G → U) : Prop :=
  ∀ ⦃a b⦄, P.active a x → P.active b x →
    P.blockProduct a b x * c (a*b) = c a * c b * D.blockProduct a b y

/-- The block at y in the target lies over the block at x in the source.
The stabilizer shrinks, the support grows, and c intertwines products and
translations on the common lines. Only c restricted to xFx⁻¹ is used. -/
structure BlockEmbedding (x y : G) (c : G → U) : Prop where
  stabilizer : D.stabilizerAt y ≤ P.stabilizerAt x
  support : P.supportAt x ≤ D.supportAt y
  product : P.MatchesProduct D x y c
  action : ∀ ⦃a t⦄, P.active a x → t ∈ D.stabilizerAt y →
    P.blockAction a t x * c (rightConjugation t a) = c a * D.blockAction a t y

variable {P D} {c : G → U}

/-- When the common support contains the target stabilizer, braided
commutativity determines the entire action comparison from the product. -/
theorem MatchesProduct.embedding (m : P.MatchesProduct D x y c)
    (le : P.supportAt x ≤ D.supportAt y) (rev : D.stabilizerAt y ≤ P.supportAt x) :
    P.BlockEmbedding D x y c := by
  refine ⟨rev.trans (P.supportAt_le x),le,m,?_⟩
  intro a t ha ht
  have ht' : P.active t x := rev ht
  have hb := P.conjugate_active ha (P.le ht')
  have p := m ha ht'
  have q := m ht' hb
  have eq : a*t = t*rightConjugation t a := by simp [rightConjugation,mul_assoc]
  rw [P.blockProduct_comm ha ht',D.blockProduct_comm (le ha) (le ht'),eq] at p
  rw [← mul_assoc, mul_assoc (P.blockProduct _ _ _) (doubleTheta _ _ _ _)] at p
  change P.blockProduct t (rightConjugation t a) x * P.blockAction a t x *
    c (t*rightConjugation t a) = _ at p
  apply mul_left_cancel (a := c t * D.blockProduct t (rightConjugation t a) y)
  calc
    _ = P.blockAction a t x * (c t * c (rightConjugation t a) *
          D.blockProduct t (rightConjugation t a) y) := by ac_rfl
    _ = _ := by rw [← q,mul_left_comm,← mul_assoc,p]; unfold blockAction; ac_rfl

end CatLib.TwistedEtaleDatum
