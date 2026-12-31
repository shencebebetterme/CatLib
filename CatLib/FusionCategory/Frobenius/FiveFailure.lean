/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FivePullback

/-! # Five-point failure and repetitions of a single action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

namespace Move
variable {π : Representation ℂ (GroupOf r 4) V}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {P : End ℂ V}

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}
    {R : Representation ℂ (GroupOf r 5) V} {A : Representation ℂ (Ordered r 5) V}
    [FiniteDimensional ℂ V]


theorem of_samples (κ : ℂ ≃+* PadicAlgCl ℓ) (s : A.IsSemisimpleRepresentation)
    (e : EdgeSemisimple A Five.chart)
    (h : ∃ μ : Hodge.Weighted.Weights (Ordered r 4), ∀ d : Sample r V, d.ρ = A → d.Solves μ) :
    AtPlace κ A := by
  obtain ⟨ν,u⟩ := h
  have w : Hodge.Weighted.System ν V := ⟨fun π t b => (u ⟨A,s,0,π,t,b,0⟩ rfl).start,
    fun π t z => (u ⟨A,s,0,π,t,0,z⟩ rfl).norm⟩
  refine ⟨e,ν,basic_of_system κ w,fun b => ?_⟩
  let i := Polygon.side0
  exact (u ⟨A,s,b,A.comp (Five.chart.edge r i),e i,0,0⟩ rfl).corners

theorem periodic (κ : ℂ ≃+* PadicAlgCl ℓ) (hr : 0 < r) (s : A.IsSemisimpleRepresentation)
    (h : PeriodicComparison A) : AtPlace κ A :=
  of_samples κ s (h.five hr s).1 (h.five hr s).2

theorem sample_of_place (d : Sample r V) (h : AtPlace κ d.ρ)
    (l : PlaceBounded κ.toRingHom d.σ) : d.InSpan := by
  have := ordered_fg r 4
  obtain ⟨_,ν,b,u⟩ := h
  obtain ⟨π,c,q⟩ := extend_bounded κ d.σ l
  have a : ∀ (σ : Representation ℂ (Ordered r 4) V), σ = discrete π → σ.IsSemisimpleRepresentation →
      ∀ z (w : cocycles₁ (Rep.of σ)),
        diff σ (lift ν w.val) (Four.zero r) = w (Four.zero r) ∧ Normalized ν σ z := by
    intro σ e s z w
    subst σ
    have m := (discrete_ss c).mpr s
    obtain ⟨B,k,y⟩ := extend_cocycle c w
    rw [show w = restrict B (External.Companion.incl _) from Subtype.ext (funext y).symm]
    exact ⟨b.start π c m B k,b.normal c m z⟩
  obtain ⟨x,y⟩ := a d.σ q.symm d.semi d.z d.c
  exact d.inSpan_of_solves (μ := ν) ⟨x,y,u d.b⟩

/-- A failed test can use several copies of the *same* five-point system
to combine the finitely many four-point normalizations. -/
def Fault (A : Representation ℂ (Ordered r 5) V) : Prop :=
  (¬ EdgeSemisimple A Five.chart) ∨ ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (d : Sample r (ι → V)), d.ρ = bundle (fun _ : ι => A) ∧ ¬ d.InSpan

theorem fault_of_failure (s : A.IsSemisimpleRepresentation)
    (k : ¬ AtPlace κ A) : Fault A := by
  by_cases e : EdgeSemisimple A Five.chart
  · right
    by_contra h
    apply k
    apply of_samples κ s e
    let I := {d : Sample r V // d.ρ = A}
    have common : ∃ μ : Hodge.Weighted.Weights (Ordered r 4), ∀ i : I, i.val.Solves μ := by
      simp only [Sample.solves_iff]
      apply simultaneous_mod (fun i : I => i.val.column) (fun _ => Sample.rhs V)
        (fun i => i.val.residual)
      intro u
      by_cases w : u.Nonempty
      · let : Nonempty u := w.to_subtype
        let d := fun i : u => i.val.val
        have y : (batch d).ρ = bundle (fun _ : u => A) :=
          congrArg bundle (funext fun i => i.val.property)
        have z : (batch d).InSpan := by
          by_contra m
          exact h ⟨u,inferInstance,inferInstance,batch d,y,m⟩
        obtain ⟨a,o⟩ := (batch d).inSpan_iff.mp z
        exact ⟨weight a,fun i j => (i.val.solves_iff _).mp (component d o ⟨i,j⟩)⟩
      exact ⟨0,fun i j => (w ⟨i,j⟩).elim⟩
    obtain ⟨ν,v⟩ := common
    exact ⟨ν,fun d y => v ⟨d,y⟩⟩
  exact Or.inl e

end Move

end Association

end CatLib.Frobenius.Growth
