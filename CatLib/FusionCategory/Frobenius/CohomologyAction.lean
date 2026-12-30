/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:35:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicDifferential
public import CatLib.FusionCategory.Frobenius.CocycleTraces

/-! # The action of a group on continuous cohomology in degree one

For a group acting on another group and compatibly on its coefficients,
form the operators on invariants, continuous cocycles and H¹. The
alternating trace on the first and last spaces is the trace on the
coefficient space minus the trace on cocycles.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap
open adicCocycles

variable {A B V K : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {ρ : Representation ℂ A V} {α : Representation ℂ B V}

/-- Equivariance of a coefficient system for an action on its group. -/
structure CoefficientAction (ρ : Representation ℂ A V) (α : Representation ℂ B V) where
  act : A →* MulAut B
  cont : Continuous fun p : A × B => act p.1 p.2
  intertwine : ∀ a b v, ρ a (α b v) = α (act a b) (ρ a v)

namespace CoefficientAction

variable (E : CoefficientAction ρ α)

theorem commute (a : A) (b : B) (v : V) :
    ρ a (α (E.act a⁻¹ b) v) = α b (ρ a v) := by
  rw [E.intertwine,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

def h0 : Representation ℂ A α.invariants where
  toFun a := (ρ a).restrict fun v hv => by
    intro b
    rw [← E.commute, hv (E.act a⁻¹ b)]
  map_one' := LinearMap.ext fun v => Subtype.ext (show ρ 1 v.val = v.val by
    rw [map_one,End.one_apply])
  map_mul' a b := LinearMap.ext fun v => Subtype.ext
    (show ρ (a*b) v.val = ρ a (ρ b v.val) by rw [map_mul,End.mul_apply])

variable (κ) in
def z1 : Representation ℂ A (adicCocycles κ α) where
  toFun a :=
    { toFun := fun z =>
        ⟨⟨fun b => ρ a (adicCocycles.eval (E.act a⁻¹ b) z), (groupCohomology.mem_cocycles₁_iff _).mpr (by
          intro g h
          change ρ a (adicCocycles.eval (E.act a⁻¹ (g*h)) z) =
            α g (ρ a (adicCocycles.eval (E.act a⁻¹ h) z)) + ρ a (adicCocycles.eval (E.act a⁻¹ g) z)
          rw [map_mul,law,map_add,E.commute])⟩,
          ((adicCocycles.continuous z).comp
            (E.cont.comp (continuous_const (y := a⁻¹) |>.prodMk continuous_id))).map (ρ a)⟩
      map_add' z w := adicCocycles.ext fun g =>
        map_add (ρ a) (adicCocycles.eval (E.act a⁻¹ g) z) (adicCocycles.eval (E.act a⁻¹ g) w)
      map_smul' r z := adicCocycles.ext fun g => map_smul (ρ a) r (adicCocycles.eval (E.act a⁻¹ g) z) }
  map_one' := LinearMap.ext fun z => adicCocycles.ext fun g => by
    change ρ 1 (adicCocycles.eval (E.act (1 : A)⁻¹ g) z) = adicCocycles.eval g z
    rw [inv_one,map_one,map_one,End.one_apply]
    rfl
  map_mul' a b := LinearMap.ext fun z => adicCocycles.ext fun g => by
    change ρ (a*b) (adicCocycles.eval (E.act (a*b)⁻¹ g) z) =
      ρ a (ρ b (adicCocycles.eval (E.act b⁻¹ (E.act a⁻¹ g)) z))
    rw [mul_inv_rev,map_mul,map_mul,MulAut.mul_apply,End.mul_apply]

theorem z1_apply (a : A) (z : adicCocycles κ α) (b : B) :
    adicCocycles.eval b (E.z1 κ a z) = ρ a (adicCocycles.eval (E.act a⁻¹ b) z) := rfl

variable (c : PlaceContinuous κ α)

theorem z1_delta (a : A) (v : V) : E.z1 κ a (delta c v) = delta c (ρ a v) := by
  apply adicCocycles.ext
  intro g
  rw [E.z1_apply,eval_delta,eval_delta,map_sub,E.commute]

set_option backward.isDefEq.respectTransparency false

def sectionMap : adicH1 κ α →ₗ[ℂ] adicCocycles κ α :=
  ((mkClass κ α).exists_rightInverse_of_surjective (range_eq_top.mpr onto)).choose

private theorem section_spec (x : adicH1 κ α) : mkClass κ α (sectionMap x) = x :=
  DFunLike.congr_fun ((mkClass κ α).exists_rightInverse_of_surjective
    (range_eq_top.mpr onto)).choose_spec x

def induced (_c : PlaceContinuous κ α) (a : A) : End ℂ (adicH1 κ α) :=
  (mkClass κ α) ∘ₗ (E.z1 κ a) ∘ₗ sectionMap

theorem induced_class (c : PlaceContinuous κ α) (a : A) (z : adicCocycles κ α) :
    E.induced c a (mkClass κ α z) = mkClass κ α (E.z1 κ a z) := by
  let w := sectionMap (mkClass κ α z) - z
  have e : w + z = sectionMap (mkClass κ α z) := by
    apply adicCocycles.ext
    intro g
    exact sub_add_cancel (adicCocycles.eval g (sectionMap (mkClass κ α z)))
      (adicCocycles.eval g z)
  have k : mkClass κ α w = 0 := by
    suffices mkClass κ α w + mkClass κ α z = 0 + mkClass κ α z from add_right_cancel this
    rw [← map_add,e,section_spec,zero_add]
  obtain ⟨v,h⟩ := (exact_class c w).mp k
  have l : mkClass κ α (E.z1 κ a w) = 0 := by
    rw [← h,z1_delta]
    exact (exact_class c _).mpr ⟨_,rfl⟩
  change mkClass κ α (E.z1 κ a (sectionMap (mkClass κ α z))) = _
  rw [← e,map_add,map_add,l,zero_add]

def h1 (c : PlaceContinuous κ α) : Representation ℂ A (adicH1 κ α) where
  toFun := E.induced c
  map_one' := LinearMap.ext fun x => by
    obtain ⟨z,rfl⟩ := onto x
    rw [E.induced_class,map_one,End.one_apply,End.one_apply]
  map_mul' a b := LinearMap.ext fun x => by
    obtain ⟨z,rfl⟩ := onto x
    rw [End.mul_apply,E.induced_class,E.induced_class,E.induced_class,
      map_mul,End.mul_apply]

theorem h1_class (c : PlaceContinuous κ α) (a : A) (z : adicCocycles κ α) :
    E.h1 c a (mkClass κ α z) = mkClass κ α (E.z1 κ a z) := E.induced_class c a z

theorem alternating_trace [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicCocycles κ α)]
    (c : PlaceContinuous κ α) (a : A) :
    trace ℂ V (ρ a) - trace ℂ _ (E.z1 κ a) =
      trace ℂ _ (E.h0 a) - trace ℂ _ (E.h1 c a) := by
  have : FiniteDimensional ℂ (adicH1 κ α) := Module.Finite.of_surjective (mkClass κ α) onto
  refine trace_exact_four α.invariants.subtype (delta c) (mkClass κ α)
    Subtype.val_injective onto ?_ (exact_class c) (fun _ => rfl)
    (fun v => (E.z1_delta c a v).symm) (fun z => (E.h1_class c a z).symm)
  intro v
  rw [delta_zero]
  exact ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,fun ⟨u,hu⟩ => hu ▸ u.property⟩

variable [FiniteDimensional ℂ V] (d : PlaceContinuous κ ρ)

include d in
theorem continuous_h0 : PlaceContinuous κ E.h0 := by
  apply PlaceContinuous.operator
  intro v
  apply PlaceContinuous.of_tests (fun f : Dual ℂ V => f.comp α.invariants.subtype)
  · intro x hx
    apply Subtype.ext
    by_contra ne
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ ne
    exact zero_ne_one ((hx f).symm.trans hf)
  · exact fun f => d (f.comp (LinearMap.applyₗ v.val))

variable [FiniteDimensional ℂ (adicCocycles κ α)] [ContinuousInv A]

include d in
theorem continuous_z1 (z : adicCocycles κ α) : PlaceContinuous κ (fun a => E.z1 κ a z) := by
  apply PlaceContinuous.of_tests
    (fun i : B × Dual ℂ V => i.2.comp (adicCocycles.eval i.1))
  · intro x hx
    apply adicCocycles.ext
    intro b
    rw [map_zero]
    by_contra ne
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ ne
    exact zero_ne_one ((hx (b,f)).symm.trans hf)
  · intro i
    exact d.apply ((adicCocycles.continuous z).comp
      (E.cont.comp (continuous_inv.prodMk (continuous_const (y := i.1))))) i.2

include d in
theorem continuous_h1 (c : PlaceContinuous κ α) : PlaceContinuous κ (E.h1 c) := by
  have : FiniteDimensional ℂ (adicH1 κ α) := Module.Finite.of_surjective (mkClass κ α) onto
  apply PlaceContinuous.operator
  intro v
  exact (E.continuous_z1 d (sectionMap v)).map (mkClass κ α)

end CoefficientAction

/-- A continuous group embedding with normal image. -/
structure NormalInclusion (i : B →* A) : Prop where
  continuous : Continuous i
  injective : Function.Injective i
  normal : i.range.Normal

namespace NormalInclusion

variable {i : B →* A} (N : NormalInclusion i)

def action : A →* MulAut B :=
  letI := N.normal
  (MulAut.congr (MonoidHom.ofInjective N.injective).symm).toMonoidHom.comp MulAut.conjNormal

theorem conjugate (a : A) (b : B) : i (N.action a b) = a * i b * a⁻¹ := by
  let := N.normal
  let e := MonoidHom.ofInjective N.injective
  exact congrArg Subtype.val (e.apply_symm_apply (MulAut.conjNormal a (e b)))

variable [CompactSpace B] [T2Space A] [IsTopologicalGroup A]

theorem continuous_action : Continuous fun x : A × B => N.action x.1 x.2 := by
  rw [(N.continuous.isClosedEmbedding N.injective).isInducing.continuous_iff]
  simp only [Function.comp_def,N.conjugate]
  exact (continuous_fst.mul (N.continuous.comp continuous_snd)).mul continuous_fst.inv

def coefficients (ρ : Representation ℂ A V) : CoefficientAction ρ (pull ρ i) where
  act := N.action
  cont := N.continuous_action
  intertwine a b v := by
    change ρ a (ρ (i b) v) = ρ (i (N.action a b)) (ρ a v)
    rw [N.conjugate,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]

@[simp] theorem coefficients_act (ρ : Representation ℂ A V) (a : A) (b : B) :
    (N.coefficients ρ).act a b = N.action a b := rfl

end NormalInclusion

end CatLib.Frobenius.External.Companion
