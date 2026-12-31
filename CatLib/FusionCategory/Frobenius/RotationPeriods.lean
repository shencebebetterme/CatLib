/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:00:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RotationSpectra

/-! # A single weighted four-point section computes every marked rotation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Primitive
open Spectrum
variable {G : Type} [Group G] {V H : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ G V} {σ : G →* G}
    {U : End ℂ V} {A : (End ℂ H)ˣ} {B : G → H →ₗ[ℂ] V} {g k x y : G}

open Sphere groupCohomology
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [T2Space G]
    {f : FreePair} {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {p : Ordered r 4 →* G}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]

open Hodge.Weighted

structure Choice (κ : ℂ ≃+* PadicAlgCl ℓ) (f : FreePair)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (r : ℕ) where
  μ : Weights (Ordered r 4)
  system : Hodge.Weighted.System μ V
  reads : ∀ t : Coordinates.Test r V,
    t.Prescribed κ (forward f) → lift μ t.b.val = 0

theorem choose (κ : ℂ ≃+* PadicAlgCl ℓ) (f : FreePair)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hr : 0 < r) :
    Nonempty (Choice κ f V r) := by
  obtain ⟨μ,h,m⟩ := Coordinates.universal r hr V κ (forward f)
  exact ⟨μ,h,m⟩

namespace Data
variable (d : Data κ ρ σ B U A) (w : Choice κ f V r)
    (ss : Representation.IsSemisimpleRepresentation (ρ.comp p))
    (t : Turn σ f g k (p (Four.zero r)) (p (Four.one r)))
    (q : radial (ρ g * U) = 1) (q' : radial (ρ k * U) = 1)

include d ss t q in
theorem reads (v : H) :
    lift w.μ (shift (d.input p v) (origin ρ B U A g v)).val = 0 := by
  apply w.reads ⟨ρ.comp p,ss,shift (d.input p v) (origin ρ B U A g v)⟩
  refine ⟨d.level t q,?_,?_⟩
  · have e : (shift (d.input p v) (origin ρ B U A g v)).val =
        fun a => shifted ρ B U A g (p a) v := by
      funext a
      rw [shifted_apply]
      change B (p a) v - (ρ (p a) _ - _) = _
      abel
    change Coordinates.Reads κ (forward f) circleᶜ (shift (d.input p v) _).val
    rw [e]
    exact d.off t q v
  change B (p (Four.zero r)) v - (ρ (p (Four.zero r)) _ - _) = 0
  rw [d.primitive q t.start,sub_self]

include d t q q' in
theorem support_gap (v : H) :
    origin ρ B U A g v - origin ρ B U A k v ∈
      Hodge.Weighted.support (shift (d.input p v) (origin ρ B U A g v)) := by
  let ι := evaluate (p (Four.zero r)) (p (Four.one r))
  let M := (Hodge.Weighted.support (shift (d.input p v) (origin ρ B U A g v))).toSubmodule
  have all (x : FreePair) : shifted ρ B U A g (ι x) v ∈ M := by
    apply (Submodule.Quotient.mk_eq_zero M).mp
    have h := (((d.continuous g).comp ι.continuous).map (LinearMap.applyₗ v)).map M.mkQ
    refine h.dense_ext (.const 0) (incl_dense _) ?_ x
    intro y
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    change shifted ρ B U A g (ι (incl _ y)) v ∈ M
    rw [show ι (incl _ y) = _ from from_loops (p := p) rfl rfl y,shifted_apply,
      sub_add_eq_add_sub,← sub_sub_eq_add_sub]
    exact mem_support _ (Coordinates.loops r y)
  have le : Submodule.span ℂ (range fun x => shifted ρ B U A g (ι x)) ≤
      M.comap (LinearMap.applyₗ v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact all x
  have ek : k = ι f * g := t.edge
  rw [ek] at q' ⊢
  exact le (d.span (ι := ι.toMonoidHom) f q q' (t.action d.group))

include d ss t q q' in
theorem period (hr : 0 < r) (flip : evaluate second first f = f⁻¹) (v : H) :
    (w.system.forms.form (ρ.comp p) ss).value (d.input p v) =
      origin ρ B U A g v - origin ρ B U A k v := by
  refine Coordinates.from_shifts hr w.system ss (d.reads w ss t q v) ?_
    (d.support_gap t q q' v)
  let a := p.comp (Four.turnPair r)
  have e : Turn σ f k g (a (Four.zero r)) (a (Four.one r)) := by
    unfold a
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,(Four.turnPair_endpoints r).1,
      (Four.turnPair_endpoints r).2]
    exact t.rev flip
  have b : Representation.IsSemisimpleRepresentation (ρ.comp a) :=
    Four.ss_reverse (fun _ : Unit => ρ.comp p) () ss
  exact d.reads w b e q' v

end Data

end Primitive

end CatLib.Frobenius.Growth
