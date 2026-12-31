/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:02:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftCorrection
public import CatLib.FusionCategory.Frobenius.FourSection

/-! # Testing compatibility in the affine span of one boundary cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]


open External

omit [FiniteDimensional ℂ V] in
theorem Selected.finish {σ : Representation ℂ (Ordered r 4) V}
    {S : FourForms V r} {s : σ.IsSemisimpleRepresentation}
    {b : cocycles₁ (Rep.of σ)} {v : V} (m : Selected S s b true v) :
    diff σ v (Four.one r) = b (Four.one r) :=
  (sub_eq_zero.mp ((m.loop _).symm.trans ((S.form σ s).finish b))).symm

theorem Family.Realizes.starts {f : Family r Inputs V}
    {S : FourForms (Copies → V) r} {μ : Weights (Ordered r 4)} (w : f.Realizes S μ) :
    diff f.doubled (lift μ f.inputs.val) (Four.zero r) = f.inputs (Four.zero r) := by
  funext i
  change f.both i (Four.zero r) (lift μ f.inputs.val i) - lift μ f.inputs.val i =
    f.b i.1 (orient r i.2 (Four.zero r))
  rw [proj]
  rcases i with ⟨i,(_|_)⟩
  · exact congrFun (w.atZero i).start base
  change f.σ i (Four.turnPair r (Four.zero r)) (lift μ (fun g => f.b i (Four.turnPair r g))) -
    lift μ (fun g => f.b i (Four.turnPair r g)) = f.b i (Four.turnPair r (Four.zero r))
  rw [(Four.turnPair_endpoints r).1]
  exact congrFun (w.atOne i).finish base

def toSide : (Copies → V) →ₗ[ℂ] (Ends → V) :=
  LinearMap.pi fun i => LinearMap.proj (some (some i.1),i.2)

namespace Sample
variable {d : Sample r V} {s : EdgeSemisimple d.ρ Five.chart}
    {μ ν : Weights (Ordered r 4)}

theorem retain (m : Normalized μ d.σ d.z)
    (k : lift ν (d.family s).inputs.val - lift μ (d.family s).inputs.val ∈
      support (shift (d.family s).inputs (lift μ (d.family s).inputs.val))) :
    Normalized ν d.σ d.z := by
  let f := d.family s
  let j (i : Bool) : Copies := (some none,i)
  have p (i : Bool) : lift ν (fun g => diff d.σ d.z (orient r i g)) =
      lift μ (fun g => diff d.σ d.z (orient r i g)) := by
    change lift ν (fun g => f.inputs g (j i)) = lift μ (fun g => f.inputs g (j i))
    rw [← proj,← proj]
    apply Core.keep k (LinearMap.proj (j i))
    intro g
    change diff d.σ d.z (orient r i g) = diff d.σ (lift μ f.inputs.val (j i)) (orient r i g)
    rw [proj]
    cases i
    · exact (congrFun m.solve _).symm
    change diff d.σ d.z (Four.turnPair r g) =
      diff d.σ (lift μ (fun a => diff d.σ d.z (Four.turnPair r a))) (Four.turnPair r g)
    rw [m.agree,m.solve]
  have t : lift ν (diff d.σ d.z) = lift μ (diff d.σ d.z) := p false
  exact ⟨by rw [t,m.solve],(p true).trans (m.agree.trans t.symm)⟩

theorem corrected (hr : 0 < r) (s : EdgeSemisimple d.ρ Five.chart)
    (h : Intrinsic d.b) : d.InSpan := by
  let f := d.family s
  obtain ⟨S⟩ := fourForms_nonempty hr (Copies → V)
  obtain ⟨a,m⟩ := f.realize S
  obtain ⟨v,core,atZero,u,hu⟩ := h
  let t := weight a
  have w : lift t f.inputs.val ∈ support f.inputs := lift_mem_span _ _
  obtain ⟨v',mem,e,z,k⟩ := core.correct hr toSide (fun _ _ => rfl)
    (fun _ => rfl) w m.starts atZero
  obtain ⟨a',eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  have g : lift (weight a') f.inputs.val = v' := (weighted_sum a' _).trans eq
  rw [← g] at e z k
  have z' := congrFun z base
  change d.σ (Four.zero r) (lift (weight a') f.inputs.val base) -
    lift (weight a') f.inputs.val base = d.c (Four.zero r) at z'
  rw [proj] at z'
  refine d.inSpan_iff.mpr ⟨a',z',retain (s := s) (normalized hr m) k,
    u,fits_iff.mp ?_⟩
  rw [lift_map] at e
  have q : lift (weight a') (boundary d.b).val = v := e
  rwa [q]

end Sample

theorem intrinsic_iff (hr : 0 < r) :
    PentagonTests r ↔ Edges r ∧ IntrinsicTests r := by
  rw [pentagon_iff hr]
  exact ⟨fun ⟨s,h⟩ => ⟨s,h.intrinsic hr s⟩,fun ⟨s,h⟩ => ⟨s,
    fun V _ _ _ d => Sample.corrected hr (s V d.ρ d.ss) (h _ _ d.ss _)⟩⟩

end CatLib.Frobenius.Hodge.Weighted
