/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:58:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommonPrimitives

/-! # Equivalence of the finite span tests and natural five-face compatibility -/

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

def coboundary (σ : Representation ℂ (Ordered r 4) V) (z : V) :
    cocycles₁ (Rep.of σ) :=
  ⟨diff σ z,(mem_cocycles₁_iff _).mpr fun g h => by
    rw [diff,diff,diff,map_mul,Module.End.mul_apply,map_sub]
    abel⟩

abbrev Inputs := Option (Option Side)
abbrev Copies := Inputs × Bool
def base : Copies := (none,false)

namespace Sample

variable (d : Sample r V)

def coeff : Inputs → Representation ℂ (Ordered r 4) V
  | none => d.σ
  | some none => d.σ
  | some (some e) => d.ρ.comp (side r e)

def cocycle : ∀ i : Inputs, cocycles₁ (Rep.of (d.coeff i))
  | none => d.c
  | some none => coboundary d.σ d.z
  | some (some e) => restrict d.b (side r e)

def family (s : EdgeSemisimple d.ρ Five.chart) : Family r Inputs V where
  σ := d.coeff
  semi := by
    rintro (_|(_|e))
    · exact d.semi
    · exact d.semi
    exact s e.property
  b := d.cocycle

variable {d} {s : EdgeSemisimple d.ρ Five.chart}
    {S : FourForms (Copies → V) r} {μ : Weights (Ordered r 4)}

theorem normalized (hr : 0 < r) (w : (d.family s).Realizes S μ) : Normalized μ d.σ d.z := by
  let i : Inputs := some none
  have h := w.atZero i
  have z : H1π _ (constant Copies ((d.family s).b i)) = 0 :=
    (H1π_eq_zero_iff _).mpr ⟨fun _ => d.z,rfl⟩
  refine ⟨funext fun g => congrFun (congrFun (h.exact_loop z) g) base,?_⟩
  have e := h.gap hr (w.atOne i)
  have zero := (S.form _ ((d.family s).semi_repeat i)).exact_zero _ z false true 1
  exact (congrFun (sub_eq_zero.mp (e.trans zero)) base).symm

theorem corners (hr : 0 < r) (w : (d.family s).Realizes S μ)
    (e : EdgeSemisimple (repeatRep Copies d.ρ) Five.chart)
    {u : Flag → Copies → V}
    (p : Primitives S _ Five.chart e (constant Copies d.b) u) :
    Corners μ d.ρ d.b (fun a => u a base) := by
  intro a
  obtain ⟨h,k,v⟩ := p a.property
  refine ⟨congrFun h base,congrFun k base,?_⟩
  let i : Inputs := some (some a)
  have q := (w.atZero i).gap hr (w.atOne i)
  exact (congrFun v base).trans (congrFun q base).symm

theorem inSpan (hr : 0 < r) (s : EdgeSemisimple d.ρ Five.chart)
    (H : FiveCompatible S) : d.InSpan := by
  obtain ⟨a,w⟩ := (d.family s).realize S
  obtain ⟨e,p⟩ := (compatible_iff S _ _).mp
    (H (repeatRep Copies d.ρ) (bundle_ss (fun _ => d.ss)))
  obtain ⟨u,v⟩ := p (constant Copies d.b)
  exact d.inSpan_iff.mpr ⟨a,congrFun (w.atZero none).start base,normalized hr w,
    _,corners hr w e v⟩

end Sample

theorem pentagon_iff (hr : 0 < r) : PentagonTests r ↔ Edges r ∧ Tests r := by
  refine ⟨fun h => ?_,fun t => t.2.pentagon t.1⟩
  have e : Edges r := by
    intro V _ _ _ ρ s
    obtain ⟨_,m⟩ := h V
    exact (m ρ s).choose
  refine ⟨e,fun V _ _ _ d => ?_⟩
  obtain ⟨S,m⟩ := (pentagonTests_iff hr).mp h (Copies → V)
  exact Sample.inSpan hr (e _ d.ρ d.ss) m

end CatLib.Frobenius.Hodge.Weighted
