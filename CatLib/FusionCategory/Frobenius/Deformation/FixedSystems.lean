/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:08:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Motion

/-! # Fixed local systems of positive characteristic
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 810000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
open IsLocalRing External.Companion Filter Topology
variable {H : Type} [Group H] [TopologicalSpace H] [IsLocalRing R] {L : MRep H D R}
    {B : MRep G D R}
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {φ : TestPoint R ℓ}
variable {p : ℕ}
open External.Companion.Weights
variable {C : Criterion G} {σ : completion G →ₜ* completion G}
    {P : MRep (completion G) D R}
variable [Group.FG G] [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R]

theorem Failure.fixed_curve [IsNoetherianRing R] (h : Failure C b o ℓ (P.comp (incl G))) (a : Adic P)
    (t : Motion C κ p σ) (w : Excluded D R ℓ p)
    (e : ∀ x, reductionHom P (σ x) = reductionHom P x) :
    ∃ (q : Ideal R) (_ : q.IsPrime), q < maximalIdeal R ∧ Curve (R ⧸ q) ∧
      CharP (R ⧸ q) ℓ ∧ ∃ U : Matrix D D (R ⧸ q),
        Intertwines ((scalar (Ideal.Quotient.mk q) P).comp σ.toMonoidHom)
          (scalar (Ideal.Quotient.mk q) P) U := by
  have r : scalar (residue R) (P.comp (incl G)) =
      scalar (residue R) (P.comp (σ.toMonoidHom.comp (incl G))) :=
    MonoidHom.ext fun g => congrArg Units.val (e (incl G g)).symm
  obtain ⟨Y,U,i,v,k,_⟩ := normalize h.toBased (a.spans (incl_dense G) h.toBased)
    (σ.toMonoidHom.comp (incl G)) r
  obtain ⟨q,hq,m,s,d,y⟩ := h.orbit.curve κ (encode Y) (congrArg encode k)
    (h.moved a t v i k) (h.no_fixed a t w i)
  let π := Ideal.Quotient.mk q
  let F := scalar π P
  have z := i.map π
  rw [← encode_scalar,← encode_scalar] at y
  rw [← encode_injective y] at z
  refine ⟨q,hq,m,s,d,π.mapMatrix U,z.unit,fun g => ?_⟩
  have := complete_quotient q
  have f := a.scalar π
  apply all_matrices
  intro n
  obtain ⟨x,l,j⟩ := approx_dense g ((f n g).and ((f.comp σ) n g))
  have tx := congrArg (level (R ⧸ q) n).mapMatrix (z.commutes x)
  change (level (R ⧸ q) n).mapMatrix (π.mapMatrix U * F (incl G x)) =
    (level (R ⧸ q) n).mapMatrix (F (σ (incl G x)) * π.mapMatrix U) at tx
  rw [map_mul,map_mul] at tx ⊢
  exact (congrArg (fun Z => (level (R ⧸ q) n).mapMatrix (π.mapMatrix U) * Z) l.symm).trans
    (tx.trans (congrArg (fun Z => Z * (level (R ⧸ q) n).mapMatrix (π.mapMatrix U)) j))

/-- Finiteness on the geometric group for fixed local systems with
coefficients in a complete local domain of dimension at most one. -/
def FixedFinite (ℓ p : ℕ) (σ : H →* H) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP R ℓ],
    Curve R → ∀ (D : Type) [Fintype D] [DecidableEq D] (L : MRep H D R), Adic L →
      (∀ x, Primary p x → L x = 1) →
      ∀ U, Intertwines (L.comp σ) L U → (range L).Finite

theorem Failure.obstruction [IsNoetherianRing R]
    (h : Failure C b o ℓ (P.comp (incl G))) (a : Adic P)
    (t : Motion C κ p σ) (w : Excluded D R ℓ p)
    (e : ∀ x, reductionHom P (σ x) = reductionHom P x) : ¬ FixedFinite ℓ p σ.toMonoidHom := by
  intro fin
  obtain ⟨q,_,m,s,d,U,i⟩ := h.fixed_curve a t w e
  let π := Ideal.Quotient.mk q
  have := finite_residue π Ideal.Quotient.mk_surjective
  have := complete_quotient q
  have k (g) (v : Primary p g) : scalar π P g = 1 :=
    (congrArg π.mapMatrix (a.primary w v)).trans (map_one _)
  have f := fin (R ⧸ q) s D (scalar π P) (a.scalar π) k U i
  exact h.infinite m (f.subset (range_comp_subset_range (incl G) (scalar π P)))

end CatLib.Frobenius.Deformation
