/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:48:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicComparison

/-! # Descent of the fan and pentagon tests to an orbit component -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

namespace Orbit
open External
variable {ι : Type} {R : ι → Representation ℂ (Ordered r n) V}

theorem fan (h : FanDetection (bundle R)) (i : ι) : FanDetection (R i) := by
  intro q m
  let z : ∀ j, cocycles₁ (Rep.of (R j)) := Pi.single i q
  have e : z i = q := Pi.single_eq_same _ _
  have t : FanExact (together R z) := by
    intro a b ha ab bn
    obtain ⟨x,u,v⟩ := m a b ha ab bn
    let X := LinearMap.single (R := ℂ) (φ := fun _ : ι => V) i x
    have k (g : Ordered r n) (d : R i g x - x = q g) :
        bundle R g X - X = together R z g := by
      funext j
      change R j g (X j) - X j = z j g
      by_cases f : j = i
      · subst j; simpa only [e,X,LinearMap.single_apply,Pi.single_eq_same] using d
      rw [show z j = 0 from Pi.single_eq_of_ne f _]
      simp [X,Pi.single_eq_of_ne f]
      rfl
    exact ⟨X,k _ u,k _ v⟩
  obtain ⟨x,w⟩ := (H1π_eq_zero_iff _).mp (h _ t)
  refine (H1π_eq_zero_iff _).mpr ⟨x i,funext fun g => ?_⟩
  have d : R i g (x i) - x i = z i g := congrFun (congrFun w g) i
  rwa [e] at d

theorem semi_component {G : Type} [Group G] {R : ι → Representation ℂ G V}
    (h : (bundle R).IsSemisimpleRepresentation) (i : ι) :
    (R i).IsSemisimpleRepresentation :=
  Disk.Slots.by_images (fun _ : Unit => ι → V) _ (fun _ => bundle R)
    (fun _ => LinearMap.proj i) (fun _ _ _ => rfl)
    (fun v => ⟨fun _ _ => v,by simp⟩) (fun _ => h)

variable {A : ι → Representation ℂ (Ordered r 5) V}

theorem edges (h : EdgeSemisimple (bundle A) Five.chart) (i : ι) :
    EdgeSemisimple (A i) Five.chart := fun {_ _ _} e =>
  semi_component (R := fun j => (A j).comp (Five.chart.edge r e)) (h e) i

/-- Solve a single sample by placing the five-point cocycle on one
summand, using the same four-point datum in every slot. -/
theorem solves [Fintype ι] [FiniteDimensional ℂ V] (o : Primitive.Choice κ f (ι → V) r)
    (h : Association.Compatible o.system.forms f (bundle A))
    (s : ∀ j, (A j).IsSemisimpleRepresentation) (i : ι)
    (d : Sample r V) (e : d.ρ = A i) : d.Solves o.μ := by
  obtain ⟨_,_,b,π,u,c,x⟩ := d
  simp only at e
  subst_vars
  let z : ∀ j, cocycles₁ (Rep.of (A j)) := Pi.single i b
  let w : ι → Sample r V := fun j => ⟨A j,s j,z j,π,u,c,x⟩
  have m : (batch w).Solves o.μ := by
    refine ⟨o.system.start _ (batch w).semi _,o.system.norm _ (batch w).semi _,?_⟩
    obtain ⟨t,l⟩ := (Hodge.compatible_iff _ _ _).mp h.chamber
    obtain ⟨v,a⟩ := l (batch w).b
    exact ⟨v,(primitives o.system t).mp a⟩
  have y := component w m i
  simpa only [w,z,Pi.single_eq_same] using y

end Orbit

end Association

end CatLib.Frobenius.Growth
