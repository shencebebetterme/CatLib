/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:49:09 +08:00
-/
import integrations.gln.CurveKernels
import CatLib.FusionCategory.Frobenius.LeadingBounds

/-! # Rigidity from the strict cohomological bound on the open

A dense finitely generated subgroup of the quotient suffices for
finiteness. The open group only needs the comparison of strict bounds
between the two coefficient places.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B Q : ProfiniteGrp.{0}} {φ : Q ≃ₜ* Q} {U : ArithmeticAction φ}
  {j : A →* U.Total} {i : B →* A} {s : B →* Q} {D : Set A} {p ℓ t q : ℕ}

namespace CurveKernel

variable (F : FrobeniusMap i U.embed s j) (e : (U.right.comp j).ker = i.range)
  (h : CurveKernel i s j D p ℓ t q)

variable [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

include F e h in
theorem rigidity_of_bounds {G : Type} [Group G] [Group.FG G] {f : G →* Q}
    (dense : DenseRange f) (onto : Function.Surjective j)
    (hp : p ≠ t) (hl : ℓ ≠ t) (hq : 1 < q) {a : A} (ha : j a = U.lift)
    (comp : F.source.ComparesBounds κ.toRingHom ι.toRingHom D a (middleRadius q))
    (detect : DetectingCurves U.embed (j '' D) t q U.lift) :
    CarriesRigidity V U.embed (j '' D) κ ι := by
  intro ρ τ c d eq rigid
  have := finite_adicH1 (α := pull (τ.linHom τ) U.embed) dense (d.cont.linHom.comp F.target.continuous)
  apply detect.rigid F.target hl d
  rw [← ha]
  apply F.below_descends
  have ir := irreducible_of_pull _ c.irr
  have := irreducible_of_pull _ d.irr
  apply comp (F.cont c.cont.linHom) (F.cont d.cont.linHom)
    (.of_surjective onto (adjoint_projections inferInstance))
    (.of_surjective onto (adjoint_projections inferInstance))
    (fun x m => (c.pure _ ⟨x,m,rfl⟩).adjoint) (fun x m => (d.pure _ ⟨x,m,rfl⟩).adjoint)
    (fun x m => adjoint_match (eq _ ⟨x,m,rfl⟩))
  let S := {x | s x = 1 ∧ Puncture j D (U.right.comp j) p ℓ t q (i x)}
  have gen : TameKernel t s S := TameKernel.of_generators (fun _ m => m.1) h
  intro l x ev
  refine F.below_of_relations a gen ((Nat.coprime_primes Fact.out Fact.out).mpr hp)
    hq ?_ c.cont rigid ev
  rintro x ⟨_,hx⟩
  have at_a : (U.right.comp j) a = External.Companion.frobenius := by
    rw [MonoidHom.comp_apply,ha]
    rfl
  obtain ⟨b,n,hn,err,pt⟩ := hx.frobenius F.arith hq e at_a
  have u := (pt.pure hp c.cont c.det c.pure).inv
  rw [inv_inv] at u
  exact ⟨b,n,hn,err,u⟩

end CurveKernel

end CatLib.Frobenius.Gln
