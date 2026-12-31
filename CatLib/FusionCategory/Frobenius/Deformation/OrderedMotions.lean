/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:10:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TestSummands
public import CatLib.FusionCategory.Frobenius.CommonChamberSolution

/-! # The two ordered tests under a weighted action
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Axes Module groupCohomology Growth Growth.Association Growth.Association.Move Growth.Torus
open Sphere Hodge Hodge.Weighted External External.Companion External.Companion.Weights
variable {r n : ℕ} {G V W D : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype D]
    {ρ : Representation ℂ G V} {A : Representation ℂ (Ordered r n) V}
    {B : Representation ℂ (Ordered r n) W}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {Q : Packets n}
variable {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}
    {J : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

theorem fan_motion (t : Testing κ p r n J f σ) (hr : 0 < r) (q : J.GoodPrime p) (ne : ℓ ≠ p) :
    Motion (fan r n) κ p σ := by
  refine ⟨fun c h => t.reflects_fan c h,?_⟩
  intro V _ _ _ R c av s U u i
  have h : PeriodicComparison (discrete R) :=
    ⟨ℓ,inferInstance,κ,p,J,f,σ,t,q,ne,R,c,rfl,av,1,by decide,U,u,
      fun g => by rw [iterate_one]; exact i g⟩
  exact h.fan hr s

theorem chamber_motion (t : Testing κ p r n J f σ) (hr : 0 < r) (q : J.GoodPrime p)
    (ne : ℓ ≠ p) (a : Aligned f δ) (Q : Packets n) :
    Motion (chamber hr Q) κ p σ := by
  obtain ⟨ν,m⟩ := Growth.Coordinates.all_ranks hr κ (Primitive.forward f)
  constructor
  · intro V _ _ _ R c h
    obtain ⟨μ,e⟩ := h
    have v : translate σ R 1 = discrete (R.comp σ.toMonoidHom) := by
      refine MonoidHom.ext fun g => ?_
      rw [translate_apply,iterate_one]
      rfl
    exact ⟨_,pulled_solution hr a t c (show Single μ Q (translate σ R 1) by rw [v]; exact e)
      (m.system hr V)⟩
  intro V _ _ _ R c av s U u i
  have k : PeriodicAt κ p σ (discrete R) :=
    ⟨R,c,rfl,av,1,by decide,U,u,fun g => by rw [iterate_one]; exact i g⟩
  exact ⟨ν,m.system hr V,(t.periodic_potential hr q ne m s k).every_chamber Q⟩

/-- The extra condition on an ordered operator is confined to
positive-characteristic systems fixed by that operator. -/
def ArithmeticOrdered (r n : ℕ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 < ℓ → ∀ κ : ℂ ≃+* PadicAlgCl ℓ,
    ∀ (F : Type) [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (q : GroupOf r n →ₜ* F) (N : ℕ),
      ∃ (p : ℕ) (J : Pencil.Chart Growth.first (GroupOf r n)) (f : FreePair)
        (σ : GroupOf r n →ₜ* GroupOf r n) (δ : GroupOf r 4 →ₜ* GroupOf r 4),
        N < p ∧ ℓ ≠ p ∧ J.GoodPrime p ∧ Testing κ p r n J f σ ∧
          Aligned f δ ∧ FixedFinite ℓ p σ.toMonoidHom ∧ ∀ x, q (σ x) = q x

theorem ArithmeticOrdered.fans (a : ArithmeticOrdered r n) (hr : 0 < r)
    [FiniteDimensional ℂ V] (s : A.IsSemisimpleRepresentation) : FanDetection A := by
  have := ordered_fg r n
  refine Enough.all (C := fan r n) ?_ s
  intro l _ h e F _ _ _ _ q N
  obtain ⟨p,J,f,σ,δ,b,u,k,t,_,v,w⟩ := a l h e F q N
  exact ⟨p,k.1,u,b,σ,fan_motion t hr k u,v,w⟩

theorem ArithmeticOrdered.single (a : ArithmeticOrdered r n) (hr : 0 < r)
    [FiniteDimensional ℂ V] (s : A.IsSemisimpleRepresentation) (Q : Packets n) :
    ∃ μ, Single μ Q A := by
  have := ordered_fg r n
  refine Enough.all (C := chamber hr Q) ?_ s
  intro l _ h e F _ _ _ _ q N
  obtain ⟨p,J,f,σ,δ,b,u,k,t,y,v,w⟩ := a l h e F q N
  exact ⟨p,k.1,u,b,σ,chamber_motion t hr k u y Q,v,w⟩

end CatLib.Frobenius.Deformation
