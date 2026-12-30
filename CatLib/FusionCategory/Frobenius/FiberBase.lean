/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:35:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExtensionCocycle
public import CatLib.FusionCategory.Frobenius.AdicFunctor

/-! # Coefficients on the base of a split group extension

The action on the invariant space factors through the base. Equivariant
projections for the total group induce equivariant projections on the
base for use in a tower of fibrations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {M B Q V K : Type} [Group M] [Group B] [Group Q]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {α : Representation ℂ B V}
variable [CompactSpace M] [T2Space B] [IsTopologicalGroup B]

namespace FiberGroup

variable (S : FiberGroup i q) (α)

local notation "β" => pull α i
local notation "E" => S.toNormalInclusion.coefficients α

def base : Representation ℂ Q (β).invariants := pull (E).h0 S.lift

theorem base_comp (b : B) : S.base α (q b) = (E).h0 b := by
  have h := S.h0_trivial α (S.left b)
  rw [S.left_spec,map_mul] at h
  change (E).h0 (S.lift (q b)) = _
  rw [← one_mul ((E).h0 (S.lift _)),← h,
    mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

theorem base_apply (b : B) (v : (β).invariants) :
    (S.base α (q b) v).val = α b v.val := by rw [S.base_comp]; rfl

def inflation : CoefficientMap q (S.base α) α where
  cont := S.quotient
  linear := (β).invariants.subtype
  equivariant := S.base_apply α

theorem inflate_injective : Function.Injective ((S.inflation α).first κ) := by
  apply (S.inflation α).surjection S.surjective Subtype.val_injective
  exact fun v hv => ⟨⟨v,fun x => hv ⟨_,S.kill x⟩⟩,rfl⟩

variable {α}

theorem continuous_base [FiniteDimensional ℂ V] (c : PlaceContinuous κ α) :
    PlaceContinuous κ (S.base α) := ((E).continuous_h0 c).comp S.lift_continuous

theorem base_projections (h : InvariantProjections α) : InvariantProjections (S.base α) := by
  intro H hH
  obtain ⟨P,m,f,e⟩ := h (H.comap q) (by infer_instance)
  have hm (v) : P v ∈ (β).invariants := fun x =>
    m v ⟨i x,show q (i x) ∈ H by rw [S.kill]; exact H.one_mem⟩
  let T := P.restrict (p := (β).invariants) (fun x _ => hm x)
  refine ⟨T,?_,?_,?_⟩
  · rintro v ⟨x,hx⟩
    apply Subtype.ext
    change α (S.lift x) (P v.val) = P v.val
    exact m v.val ⟨S.lift x,show q (S.lift x) ∈ H by rwa [S.right]⟩
  · intro v hv
    apply Subtype.ext
    apply f
    intro b
    change α b.val v.val = v.val
    rw [← S.base_apply]
    exact congrArg Subtype.val (hv ⟨_,b.2⟩)
  intro x v
  exact Subtype.ext (e (S.lift x) v.val)

end FiberGroup

end CatLib.Frobenius.External.Companion
