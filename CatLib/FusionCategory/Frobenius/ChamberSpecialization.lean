/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:01:34 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.SimultaneousTables
public import CatLib.FusionCategory.Frobenius.AbelianInterpolation

/-! # Chamber solutions at a common time
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Association.Move
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Sphere
open scoped TensorProduct
variable {ℓ r n k m : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V W G : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : GroupOf r n →ₜ* GroupOf r n} {R : Representation ℂ (GroupOf r n) V}
    {T : Representation ℂ (GroupOf r n) W}
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}


open groupCohomology Hodge Hodge.Weighted External
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {η : Representation ℂ G U}
  {μ : Hodge.Weighted.Weights (Ordered r 4)}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {p : ℕ} {D : Pencil.Chart Growth.first (GroupOf r n)} {f : FreePair}


variable {Q : Packets n} {δ : GroupOf r 4 →ₜ* GroupOf r 4}

structure Single (μ : Hodge.Weighted.Weights (Ordered r 4)) (Q : Packets n)
    (A : Representation ℂ (Ordered r n) V) : Prop where
  system : Hodge.Weighted.System μ V
  solve : Hodge.Compatible system.forms A Q

theorem compatible_corners (h : Hodge.Weighted.System μ V) :
    Hodge.Compatible h.forms A Q ↔ EdgeSemisimple A Q ∧
      ∀ b : cocycles₁ (Rep.of A), ∃ u, AtCorners Q μ A b u := by
  rw [Hodge.compatible_iff]
  constructor
  · rintro ⟨s,k⟩
    refine ⟨s,fun b => ?_⟩
    obtain ⟨u,l⟩ := k b
    refine ⟨u,fun e => ?_⟩
    obtain ⟨x,y,z⟩ := l e.property
    rw [Hodge.Weighted.period] at z
    exact ⟨x,y,z⟩
  rintro ⟨s,k⟩
  refine ⟨s,fun b => ?_⟩
  obtain ⟨u,l⟩ := k b
  refine ⟨u,?_⟩
  intro i j x e
  rw [Hodge.Weighted.period]
  exact l ⟨(i,j,x),e⟩

theorem Single.conditions (h : Single μ Q A) :
    EdgeSemisimple A Q ∧ FaceConditions Q μ A := by
  obtain ⟨s,k⟩ := (compatible_corners h.system).mp h.solve
  exact ⟨s,Torus.conditions h.system s k⟩

theorem Single.project (h : Single μ Q B) (s : Summand A B)
    (w : Hodge.Weighted.System μ V) : Single μ Q A :=
  ⟨w,s.compatible w h.system h.solve⟩

theorem Single.correct {ν : Hodge.Weighted.Weights (Ordered r 4)} (hr : 0 < r)
    (v : Hodge.Weighted.System ν V) (s : EdgeSemisimple A Q) (k : FaceConditions Q μ A) :
    Single (Correction.adjust μ ν) Q A := by
  obtain ⟨w,c⟩ := k.adjust hr v s
  exact ⟨w,(compatible_corners w).mpr ⟨s,c⟩⟩

theorem generic_edges {Y : Point κ → Representation ℂ (Ordered r n) V} (v : VariesAction Y)
    (s : ∀ χ, EdgeSemisimple (Y (atRoots κ χ)) Q) :
    Generic fun φ => EdgeSemisimple (Y φ) Q := by
  have a (e : Side) : Generic fun φ =>
      Representation.IsSemisimpleRepresentation ((Y φ).comp (onSide Q r e)) :=
    generic_semi (Y := fun φ => (Y φ).comp (onSide Q r e))
      (fun g => v (onSide Q r e g)) (fun χ => s χ e.property)
  exact (Generic.all a).mono fun φ h {i j k} e => h ⟨(i,j,k),e⟩


section
open External.Companion External.Companion.Weights Association Sphere Hodge External
variable {ℓ r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ι : Type} [Fintype ι] {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    {A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)}

    {Y : ∀ i, Point κ → Representation ℂ (Ordered r (n i)) (V i)}
    {Q : ∀ i, Packets (n i)}

open Hodge.Weighted

theorem common_sample (w : UniformOrdered r) (hr : 0 < r) (Q : ∀ i, Packets (n i))
    (hn : ∀ i, 0 < n i) (v : ∀ i, VariesAction (Y i))
    (a : ∀ i χ, (Y i (atRoots κ χ)).IsSemisimpleRepresentation ∧
      RecurrentAt κ (Y i (atRoots κ χ))) :
    ∃ j μ, ∀ i, Single μ (Q i) (Y i (atTime κ j)) := by
  obtain ⟨ν,u⟩ := w.fixed_place hr κ
  have c (i) (χ) := u (n i) (hn i) (V i) _ (a i χ).1 (a i χ).2
  have b (i) (χ) := Single.conditions
    (show Single ν (Q i) (Y i (atRoots κ χ)) from ⟨(c i χ).system,(c i χ).solve _⟩)
  have e := Generic.all (fun i => generic_edges (v i) (fun χ => (b i χ).1))
  have h := Table.specialize v (Q := Q) (fun χ => ⟨ν,fun i => (b i χ).2⟩)
  obtain ⟨j,_,⟨s,μ,t⟩,_⟩ := (e.and h).pair
  obtain ⟨ξ,l⟩ := Growth.Coordinates.all_ranks hr κ id
  exact ⟨j,_,fun i => Single.correct hr (l.system hr (V i)) (s i) (t i)⟩

end
end CatLib.Frobenius.Growth.Torus
