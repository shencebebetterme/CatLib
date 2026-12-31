/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:12:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TransportPeriods
public import CatLib.FusionCategory.Frobenius.FrameTransport

/-! # One compatible system over all braid markings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology ArtinBraid ColoredBraid Disk
variable {n a b c d i j r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {I : Type} {J : Type*} {w : Fin n → J}

variable {S : Hodge.FourForms V r}

theorem Compatible.congr {τ τ' : Representation ℂ (Ordered r n) V}
    (h : Compatible S f τ') (L : Module.End ℂ V) (bij : Bijective L)
    (eq : ∀ x v, L (τ x v) = τ' x (L v)) : Compatible S f τ := by
  refine ⟨(semisimple_intertwiner _ _ L bij eq).mpr h.semi,h.coherent,?_⟩
  intro q
  let q' : cocycles₁ (Rep.of τ') := ⟨fun g => L (q g),by
    apply (mem_cocycles₁_iff _).mpr
    intro g k
    change L (q (g*k)) = τ' g (L (q k)) + L (q g)
    rw [(mem_cocycles₁_iff q).mp q.2,map_add,eq]⟩
  obtain ⟨v,t⟩ := h.lifts q'
  choose u eu using fun g => bij.surjective (v g)
  refine ⟨u,?_,?_⟩
  · intro g i j hg ij jn e
    apply bij.injective
    rw [map_sub,eq,eu]
    exact t.fixed hg ij jn e
  · intro a b c d g k hg p
    obtain ⟨l,x,y,s,m⟩ := t.along hg p
    have e : ∀ j w, L ((τ.comp l) j w) = (τ'.comp l) j (L w) := fun j => eq (l j)
    have sl := (semisimple_intertwiner (τ.comp l) (τ'.comp l) L bij e).mpr s
    refine ⟨l,x,y,sl,bij.injective ?_⟩
    rw [map_sub,eu,eu,← m]
    exact S.flat _ _ sl s L e (restrict q l) (restrict q' l)
      ⟨0,fun _ => by rw [map_zero,sub_zero]; exact sub_self _⟩ false true 1

theorem chart_conjugate (r : ℕ) (w : Fin n → J) {x y : GroupOn n}
    (e : endpointPerm n x = endpointPerm n y) :
    ∃ g : Colored r w, ∀ z, g * Cuts.chartMap r w x z = Cuts.chartMap r w y z * g := by
  have mem : y * x⁻¹ ∈ (endpointPerm n).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  let a : stabilizer w := ⟨y * x⁻¹,pure_le_stabilizer w mem⟩
  refine ⟨projection r _ a,?_⟩
  intro z
  obtain ⟨b,rfl⟩ := projection_surjective r _ z
  let c (t : GroupOn n) : stabilizer w :=
    ⟨t * b.val * t⁻¹,pure_le_stabilizer w
      ((inferInstance : (endpointPerm n).ker.Normal).conj_mem _ b.property t)⟩
  change projection r _ a * projection r _ (c x) = projection r _ (c y) * projection r _ a
  rw [← map_mul,← map_mul]
  apply congrArg (projection r _)
  apply Subtype.ext
  change y * x⁻¹ * (x * b.val * x⁻¹) = y * b.val * y⁻¹ * (y * x⁻¹)
  group

variable {τ : Representation ℂ (Colored r w) V}

theorem all_markings [FiniteDimensional ℂ V] (a : WeightedOrdered r n) (hr : 0 < r)
    (h : ∀ x, Prepared κ (τ.comp (Cuts.chartMap r w x))) :
    ∃ (S : Hodge.FourForms V r) (f : FreePair), ∀ x, Compatible S f (τ.comp (Cuts.chartMap r w x)) := by
  let y := fun i : range (endpointPerm n) => i.property.choose
  obtain ⟨S,f,k⟩ := simultaneous a hr (fun i => τ.comp (Cuts.chartMap r w (y i))) (fun i => h (y i))
  refine ⟨S,f,fun x => ?_⟩
  let i : range (endpointPerm n) := ⟨endpointPerm n x,x,rfl⟩
  obtain ⟨g,m⟩ := chart_conjugate r w (x := x) (y := y i) i.property.choose_spec.symm
  apply (k i).congr (τ g)
  · exact ⟨Function.LeftInverse.injective (Representation.inv_self_apply τ g),fun v =>
      ⟨τ g⁻¹ v,Representation.self_inv_apply τ g v⟩⟩
  · intro z v
    change τ g (τ (Cuts.chartMap r w x z) v) = τ (Cuts.chartMap r w (y i) z) (τ g v)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,m]

end Association

end CatLib.Frobenius.Growth
