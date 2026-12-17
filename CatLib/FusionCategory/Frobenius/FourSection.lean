/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:46:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourAverage
public import CatLib.FusionCategory.Frobenius.OrderedForms

/-! # Simultaneous natural four-point forms

Center each cocycle using an average on matrix coefficients and then
choose the two local primitives by finite inertia averaging. Centering
removes coboundaries before either primitive is chosen. This constructs
the four-point data for all systems at once, independently of the
higher-point chamber compatibility condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open groupCohomology Boundary Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace FourSection
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (A : Four.Average r V) {ρ σ : Representation ℂ (Ordered r 4) V}

private def center (b : cocycles₁ (Rep.of ρ)) : cocycles₁ (Rep.of ρ) :=
  ⟨fun g => b g + (ρ g (A.val b.val) - A.val b.val),
    (mem_cocycles₁_iff _).mpr fun g h => by
      rw [(mem_cocycles₁_iff b).mp b.2,map_mul,Module.End.mul_apply,map_add,map_sub]
      change ρ g (b h) + b g + _ = ρ g (b h) + (ρ g (ρ h _) - ρ g _) + _
      abel⟩

private theorem center_apply (b : cocycles₁ (Rep.of ρ)) (g : (Ordered r 4)) :
    center A b g = b g + (ρ g (A.val b.val) - A.val b.val) := rfl

private theorem center_map (s : σ.IsSemisimpleRepresentation)
    (f : (Ordered r 4) →* (Ordered r 4)) (hf : ∀ b, A.val (fun g => b (f g)) = A.val b)
    (L : Module.End ℂ V) (he : ∀ g x, L (ρ (f g) x) = σ g (L x))
    (b : cocycles₁ (Rep.of ρ)) (c : cocycles₁ (Rep.of σ))
    (z : V) (hz : ∀ g, L (b (f g)) - c g = σ g z - z) (g : (Ordered r 4)) :
    L (center A b (f g)) = center A c g := by
  have h : L (A.val b.val) - A.val c.val = A.val (fun h => σ h z) - z := by
    rw [← hf b.val,A.natural,← map_sub]
    have e : (fun g => L (b (f g))) - c.val = (fun h => σ h z) - (fun _ => z) :=
      funext hz
    exact (congrArg A.val e).trans (by rw [map_sub,A.const])
  rw [center_apply,center_apply,map_add,map_sub,he,
    eq_add_of_sub_eq (hz g),eq_add_of_sub_eq h,map_add,map_sub,A.fixed σ s]
  abel

private def endLoop (r : ℕ) : Bool → Ordered r 4
  | false => Four.zero r
  | true => Four.one r

private def traverse (ρ : Representation ℂ (Ordered r 4) V) (i j : Bool) (g : (Ordered r 4)) :
    cocycles₁ (Rep.of ρ) →ₗ[ℂ] V where
  toFun b := b g - ρ g (primitive b r (endLoop r j)) + primitive b r (endLoop r i)
  map_add' b c := by
    have add (h) : (b + c : cocycles₁ (Rep.of ρ)) h = b h + c h := rfl
    simp only [primitive,add,Finset.sum_add_distrib,neg_add,smul_add,map_add]
    abel
  map_smul' x b := by
    have sm (h) : (x • b : cocycles₁ (Rep.of ρ)) h = x • b h := rfl
    simp only [primitive,sm,← Finset.smul_sum,← smul_neg,RingHom.id_apply,smul_sub,
      smul_add,smul_comm (r : ℂ)⁻¹ x,map_smul]

private def centered (ρ : Representation ℂ (Ordered r 4) V) :
    Module.End ℂ (cocycles₁ (Rep.of ρ)) where
  toFun := center A
  map_add' b c := by
    apply Subtype.ext
    funext g
    change center A (b+c) g = center A b g + center A c g
    rw [center_apply,center_apply,center_apply]
    change b g + c g + (ρ g (A.val (b.val+c.val)) - A.val (b.val+c.val)) = _
    rw [map_add,map_add]
    abel
  map_smul' x b := by
    apply Subtype.ext
    funext g
    change center A (x • b) g = x • center A b g
    rw [center_apply,center_apply]
    change x • b g + (ρ g (A.val (x • b.val)) - A.val (x • b.val)) = _
    rw [map_smul,map_smul,smul_add,smul_sub]

private def form (hr : 0 < r) (s : ρ.IsSemisimpleRepresentation) : Interval (Rep.of ρ) where
  path i j g := (traverse ρ i j g).comp (centered A ρ)
  compose i j k g h b := by
    simp only [LinearMap.comp_apply,traverse,LinearMap.coe_mk,AddHom.coe_mk,
      (mem_cocycles₁_iff (centered A ρ b)).mp (centered A ρ b).2,
      map_mul,Module.End.mul_apply,map_add,map_sub]
    abel
  represents i b := by
    refine ⟨primitive (center A b) r (endLoop r i) - A.val b.val,fun g => ?_⟩
    change center A b g - ρ g (primitive (center A b) r _) + primitive (center A b) r _ =
      b g - (ρ g (_ - _) - _)
    rw [center_apply,map_sub]
    abel
  exact_zero b h i j g := by
    obtain ⟨z,hz⟩ := (H1π_eq_zero_iff b).mp h
    have e : centered A ρ b = 0 := by
      apply Subtype.ext
      funext k
      have eq := center_map A s (MonoidHom.id _) (fun _ => rfl) LinearMap.id
        (ρ := ρ) (fun _ _ => rfl) b 0 z (fun a => (sub_zero _).trans (congrFun hz a).symm) k
      change center A b k = center A (0 : cocycles₁ (Rep.of ρ)) k at eq
      change center A b k = 0
      rw [eq,center_apply]
      change (0 : V) + (ρ k (A.val 0) - A.val 0) = 0
      rw [map_zero,map_zero,sub_zero,zero_add]
    rw [LinearMap.comp_apply,e,map_zero]
  start b := by
    let c := center A b
    let g := Four.zero r
    change c g - ρ g (primitive c r g) + primitive c r g = 0
    rw [← primitive_eq c hr (g := g) (Four.pair_period r _)]
    change ρ g _ - _ - ρ g _ + _ = 0
    abel
  finish b := by
    let c := center A b
    let g := Four.one r
    change c g - ρ g (primitive c r g) + primitive c r g = 0
    rw [← primitive_eq c hr (g := g) (Four.pair_period r _)]
    change ρ g _ - _ - ρ g _ + _ = 0
    abel

private theorem preserves (hr : 0 < r)
    (s : ρ.IsSemisimpleRepresentation) (t : σ.IsSemisimpleRepresentation)
    (e : Bool → Bool) (f : (Ordered r 4) →* (Ordered r 4)) (hf : ∀ b, A.val (fun g => b (f g)) = A.val b)
    (ends : ∀ i, endLoop r (e i) = f (endLoop r i))
    (L : Module.End ℂ V) (he : ∀ g x, L (ρ (f g) x) = σ g (L x)) :
    Preserves (form A hr s).toIntegral (form A hr t).toIntegral e f L := by
  rintro b c ⟨z,hz⟩ i j g
  have eq := center_map A t f hf L he b c z hz
  have prim (k) : L (primitive (center A b) r (endLoop r (e k))) =
      primitive (center A c) r (endLoop r k) := by
    simp only [primitive,ends,← map_pow,map_smul,map_neg,map_sum,eq]
  change L (center A b (f g) - ρ (f g) (primitive (center A b) r (endLoop r (e j))) +
    primitive (center A b) r (endLoop r (e i))) =
    center A c g - σ g (primitive (center A c) r (endLoop r j)) +
      primitive (center A c) r (endLoop r i)
  rw [map_add,map_sub,he,prim,prim,eq]

private def system (hr : 0 < r) : FourForms V r where
  form _ s := form A hr s
  flat _ _ s t := preserves A hr s t id (MonoidHom.id _) (fun _ => rfl) (fun _ => rfl)
  swap _ _ s t := preserves A hr s t Bool.not (Four.turnPair r) A.swap (by
    rintro (_|_)
    · exact (Four.turnPair_endpoints r).1.symm
    · exact (Four.turnPair_endpoints r).2.symm)

end FourSection

/-- The four-point part of the ordered forms input, for every positive level. -/
theorem fourForms_nonempty {r : ℕ} (hr : 0 < r) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Nonempty (FourForms V r) := by
  obtain ⟨A⟩ := Four.average_exists r V
  exact ⟨FourSection.system A hr⟩

end CatLib.Frobenius.Hodge
