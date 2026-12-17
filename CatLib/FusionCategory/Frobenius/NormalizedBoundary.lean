/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:50:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSemisimple

/-! # The normalized-boundary theorem in local-system coordinates

A boundary component is covered by a product of framed moduli
spaces. The map to a moving component can have a kernel. The only
image condition used is containment in a proper split product,
in some ordering of the packets of strands.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open groupCohomology Boundary Sphere Disk Disk.Cuts ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Corollary 5.5(3) of [16] on an ordered framed sphere. The input
family indexes the components of the normalized boundary. -/
def JointRestriction {G : Type} [Group G] {J : Type}
    {H : J → Type} [∀ j, Group (H j)] (boundary : ∀ j, H j →* G) : Prop :=
  ∀ (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B], B.ρ.IsSemisimpleRepresentation →
    ∀ b : cocycles₁ B,
    (∀ j, H1π (pull B (boundary j)) (restrict b (boundary j)) = 0) → H1π B b = 0

/-- Genus-zero instance in the gluing coordinates of [15, §2].
Here G is the fundamental group of the framed central component.
The map to its image on the marked sphere is denoted by q. -/
def NormalizedBoundary : Prop :=
  ∀ {I : Type 1} {n : ℕ} (w : Fin n → I) (r : ℕ), 0 < r →
    ∀ (a : GroupOn n) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 5 ≤ S.card →
    ∃ (G : Type) (_ : Group G) (q : G →* moving r w a S)
      (J : Type) (H : J → Type) (_ : ∀ j, Group (H j)) (d : ∀ j, H j →* G),
    Function.Surjective q ∧ JointRestriction d ∧
    ∀ j, ∃ (a' : GroupOn n) (T : Finset ℕ) (ok : T ⊆ Finset.Icc 1 n)
      (i k : ℕ), T.card = S.card ∧ Proper T i k ∧
      ∀ x, (q (d j x)).val ∈ (glue r w a' T i k ok).range

theorem boundary_injection (ref : NormalizedBoundary)
    {I : Type 1} {n r : ℕ} {w : Fin n → I} (hr : 0 < r)
    {A : Rep.{0} ℂ (Colored r w)} [FiniteDimensional ℂ A] (ss : Cuts.Semisimple A) :
    BoundaryInjection A := by
  intro s hs _ b hb a S ok size
  obtain ⟨G,grp,q,J,H,inst,d,onto,inj,cover⟩ := ref w r hr a S ok (by omega)
  let f := (moving r w a S).subtype.comp q
  let : FiniteDimensional ℂ (pull A f) := inferInstanceAs (FiniteDimensional ℂ A)
  have sem : (pull A f).ρ.IsSemisimpleRepresentation := by
    apply factor_semisimple (ss a S ok) q
    intro x
    obtain ⟨g,rfl⟩ := onto x
    exact ⟨g,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
  have van : H1π (pull A f) (restrict b f) = 0 := by
    refine inj _ sem _ fun j => (trivialAlong_iff _ _).mp ?_
    obtain ⟨a',T,ok',i,k,e,proper,im⟩ := cover j
    obtain ⟨v,hv⟩ := hb a' T ok' (e.trans size) i k proper
    refine ⟨v,fun x => ?_⟩
    obtain ⟨y,hy⟩ := im x
    change A.ρ (q (d j x)).val v - v = b (q (d j x)).val
    rw [← hy]
    exact hv y
  obtain ⟨v,hv⟩ := (trivialAlong_iff b f).mpr van
  refine ⟨v,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := onto x
  exact hv y

end CatLib.Frobenius.External
