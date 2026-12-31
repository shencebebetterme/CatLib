/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:57:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SelectedPrimitives

/-! # Common loop weights for a finite family and its reversals -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]


variable {ι : Type} [Fintype ι]

abbrev repeatRep (J : Type) {G : Type} [Group G] (σ : Representation ℂ G V) :=
  bundle (fun _ : J => σ)

def constant (J : Type) {G : Type} [Group G] {σ : Representation ℂ G V}
    (b : cocycles₁ (Rep.of σ)) :
    cocycles₁ (Rep.of (repeatRep J σ)) :=
  together _ (fun _ => b)

def copy (i : ι) : Module.End ℂ (ι → V) := LinearMap.pi (fun _ => LinearMap.proj i)

structure Family (r : ℕ) (ι V : Type) [AddCommGroup V] [Module ℂ V] where
  σ : ι → Representation ℂ (Ordered r 4) V
  semi : ∀ i, (σ i).IsSemisimpleRepresentation
  b : ∀ i, cocycles₁ (Rep.of (σ i))

namespace Family

variable (f : Family r ι V)
local notation "J" => ι × Bool

def both (i : ι × Bool) : Representation ℂ (Ordered r 4) V :=
  (f.σ i.1).comp (orient r i.2)

omit [FiniteDimensional ℂ V] [Fintype ι] in
theorem semi_both (i : ι × Bool) : (f.both i).IsSemisimpleRepresentation := by
  rcases i with ⟨i,(_|_)⟩
  · exact f.semi i
  exact Four.ss_reverse f.σ i (f.semi i)

def doubled : Representation ℂ (Ordered r 4) ((ι × Bool) → V) := bundle f.both

omit [FiniteDimensional ℂ V] in
theorem semi_doubled : f.doubled.IsSemisimpleRepresentation := bundle_ss f.semi_both

def inputs : cocycles₁ (Rep.of f.doubled) :=
  together f.both fun i => restrict (f.b i.1) (orient r i.2)

omit [FiniteDimensional ℂ V] in
theorem semi_repeat (i : ι) : (repeatRep (ι × Bool) (f.σ i)).IsSemisimpleRepresentation :=
  bundle_ss fun _ => f.semi i

structure Realizes (S : FourForms ((ι × Bool) → V) r) (μ : Weights (Ordered r 4)) : Prop where
  atZero : ∀ i, Selected S (f.semi_repeat i) (constant _ (f.b i)) false
    (fun _ => lift μ (f.b i).val)
  atOne : ∀ i, Selected S (f.semi_repeat i) (constant _ (f.b i)) true
    (fun _ => lift μ (fun g => f.b i (Four.turnPair r g)))

/-- A single finite linear combination of loop evaluations realizes
the canonical primitives at both ends of all members of the family. -/
theorem realize (S : FourForms ((ι × Bool) → V) r) :
    ∃ a : Ordered r 4 →₀ ℂ, f.Realizes S (weight a) := by
  obtain ⟨v,h⟩ := select S f.semi_doubled f.inputs false
  obtain ⟨a,e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h.mem
  have eq : lift (weight a) f.inputs.val = v := (weighted_sum a _).trans e
  have k (i : J) : copy i v = fun _ => lift (weight a) (fun g => f.inputs g i) := by
    rw [← eq]
    exact funext fun _ => proj _ f.inputs.val i
  refine ⟨a,fun i => ?_,fun i => ?_⟩
  · have z := h.same (c := constant (ι × Bool) (f.b i)) (f.semi_repeat i)
      (copy (i,false)) (fun _ _ => rfl) (fun _ => rfl)
    rw [k] at z
    exact z
  have o := h.other (c := constant (ι × Bool) (f.b i)) (f.semi_repeat i)
    (copy (i,true)) (fun g w => ?_) (fun g => ?_)
  · rw [k] at o
    exact o
  · funext j
    change f.σ i (Four.turnPair r (Four.turnPair r g)) (w (i,true)) = f.σ i g (w (i,true))
    rw [Four.turnPair_involutive]
  funext j
  change f.b i (Four.turnPair r (Four.turnPair r g)) = f.b i g
  rw [Four.turnPair_involutive]

end Family

end CatLib.Frobenius.Hodge.Weighted
