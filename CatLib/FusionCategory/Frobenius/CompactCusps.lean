/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:57:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActionsOnSlices

/-! # Compactness of lifts preserving some place above a cusp -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {σ : RingAut k} {α : RingAut N}

def Centered (k : Type) [Field k] [Algebra k N] (t : N) (α : RingAut N) : Prop :=
  ∃ U : ValuationSubring N, constants k U ∧ U.valuation t < 1 ∧ ∀ v, α v ∈ U ↔ v ∈ U

def lifts (k : Type) [Field k] [Algebra k N] (x t : N) (α : RingAut N) : Set (Γ k x) :=
  {g | Centered k t (g.toRingEquiv * α)}

theorem cusp_exists_at [Algebra.IsAlgebraic (Base k x) N] (tr : Transcendental k x) (c : Coord x t) :
    ∃ U : ValuationSubring N, constants k U ∧ U.valuation t < 1 := by
  have : Algebra.IsAlgebraic (Base k t) N := by rw [Base,← c.field]; infer_instance
  obtain ⟨U,d⟩ := divisor_exists (ind (c.trans tr)) (X_prime (i := ()) (R := k))
  refine ⟨U,fun a => ?_,?_⟩
  · rw [← aeval_C (pt t) a]
    exact d.mem _
  simpa only [aeval_X,pt] using (d.small _).mpr (dvd_refl _)

variable [Infinite k] [IsAlgClosed N] [Algebra.IsAlgebraic (Base k x) N]

theorem compact_lifts (tr : Transcendental k x) (c : Coord x t) (a : Semi x α σ) :
    IsCompact (lifts k x t α) := by
  have : CompactSpace (Γ k x) := geometric_compact
  obtain ⟨R,d,v⟩ := cusp_exists_at tr c
  let f (s : Γ k x × Γ k x) := s.1 * s.2 * a.act s.1⁻¹
  have u : Continuous f :=
    (continuous_fst.mul continuous_snd).mul (a.continuous.comp continuous_fst.inv)
  let T := {s : Γ k x × Γ k x | ∀ y, f s (α y) ∈ R ↔ y ∈ R}
  have cl : IsClosed T := closed_all (r := fun s y => f s (α y) ∈ R ↔ y ∈ R)
    (fun y => closed_orbit ((Affine.generic_locally_constant (K := Base k x) (α y)).comp_continuous u)
      (fun z => z ∈ R ↔ y ∈ R))
  have f_eq (e g : Γ k x) (y : N) :
      f (e,g) (α y) = e (g (α (e.symm y))) := by
    change e (g (α (e.symm (α.symm (α y))))) = _
    rw [α.symm_apply_apply]
  have eq : Prod.snd '' T = lifts k x t α := by
    apply Set.ext
    intro g
    constructor
    · rintro ⟨⟨e,g⟩,m,rfl⟩
      change ∀ y, f (e,g) (α y) ∈ R ↔ y ∈ R at m
      refine ⟨R.comap e.toRingHom,d.comap e,?_,fun y => ?_⟩
      · rw [small_preimage,show e.toRingHom t = t from c.fixed e.toRingEquiv (fixes_x e)]
        exact v
      have l := m (e y)
      rw [f_eq,e.symm_apply_apply] at l
      exact l
    rintro ⟨W,w,sm,p⟩
    obtain ⟨e,b⟩ := c.conjugate w d sm v
    refine ⟨(e,g),fun y => ?_,rfl⟩
    rw [f_eq,b]
    exact (p (e.symm y)).trans ((b _).symm.trans (by rw [e.apply_symm_apply]))
  rw [← eq]
  exact cl.isCompact.image continuous_snd

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
