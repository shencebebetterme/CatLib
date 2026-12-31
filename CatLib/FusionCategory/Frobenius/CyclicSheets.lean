/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:46:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SheetAction

/-! # An induced cyclic representation at a non-Archimedean place. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module
namespace Chart
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  (D : Chart x G)


variable {ρ : Representation ℂ G V} {v : V}

theorem moves (i : D.Sheets) (h : D.sheet) :
    (D.rep i * h.val)⁻¹ • i = D.base := by
  rw [inv_smul_eq_iff,base,smul_class,mul_one,QuotientGroup.mk_mul_of_mem _ h.property,
    rep_class]

theorem support (ρ : Representation ℂ G V) (v : V) (i : D.Sheets) (h : D.sheet) :
    D.action ρ (D.rep i * h.val) (Pi.single D.base v) = Pi.single i (ρ (D.map h) v) := by
  funext j
  rw [at_sheet]
  by_cases e : j = i
  · subst j
    have eq : D.step (D.rep i * h.val) i = D.map h := by
      apply congrArg D.map
      apply Subtype.ext
      change (D.rep i)⁻¹ * _ * D.rep _ = h.val
      rw [moves,base_rep,mul_one,inv_mul_cancel_left]
    rw [eq,moves,Pi.single_eq_same,Pi.single_eq_same]
  have ne : (D.rep i * h.val)⁻¹ • j ≠ D.base := fun t =>
    e (MulAction.injective _ (t.trans (D.moves i h).symm))
  rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne e,map_zero]

theorem spanning (s : Spanning ρ v) : Spanning (D.action ρ) (Pi.single D.base v) := by
  intro S h
  have e (i : D.Sheets) : S.comap (LinearMap.single ℂ (fun _ => V) i) = ⊤ := by
    apply s
    intro g
    obtain ⟨l,rfl⟩ := D.onto g
    change Pi.single i (ρ (D.map l) v) ∈ S
    rw [← D.support]
    exact h _
  apply top_unique
  intro z _
  let _ := Fintype.ofFinite D.Sheets
  rw [← Finset.univ_sum_single z]
  apply Submodule.sum_mem
  intro i _
  show z i ∈ S.comap (LinearMap.single ℂ (fun _ => V) i)
  rw [e]
  trivial

variable [IsTopologicalGroup F]

theorem action_continuous (i : D.Sheets) : Continuous fun g : F => g⁻¹ • i := by
  have c : Continuous fun g : F => (↑(g⁻¹ * D.rep i) : D.Sheets) :=
    QuotientGroup.continuous_mk.comp (continuous_inv.mul continuous_const)
  simpa only [← D.smul_class,D.rep_class] using c

theorem step_continuous (i : D.Sheets) : Continuous fun g : F => D.step g i := by
  have : DiscreteTopology D.Sheets := QuotientGroup.discreteTopology D.op
  have c : Continuous D.rep := continuous_of_discreteTopology
  exact D.map.continuous.comp (((continuous_const.mul continuous_id).mul
    (c.comp (D.action_continuous i))).subtype_mk _)

theorem continuous [FiniteDimensional ℂ V] (c : PlaceContinuous κ.toRingHom ρ) :
    PlaceContinuous κ.toRingHom (D.action ρ) := by
  let _ := Fintype.ofFinite D.Sheets
  have : DiscreteTopology D.Sheets := QuotientGroup.discreteTopology D.op
  apply PlaceContinuous.operator
  intro w
  let u : D.Sheets × Dual ℂ V → Dual ℂ (D.Sheets → V) :=
    fun a => a.2.comp (LinearMap.proj a.1)
  apply PlaceContinuous.of_tests u
  · intro z h
    funext i
    by_contra n
    obtain ⟨l,t⟩ := Projective.exists_dual_eq_one ℂ (show z i ≠ 0 from n)
    exact zero_ne_one ((h (i,l)).symm.trans t)
  intro a
  have b : PlaceContinuous κ.toRingHom w := fun _ => continuous_of_discreteTopology
  exact ((c.comp (D.step_continuous a.1)).apply (b.comp (D.action_continuous a.1))) a.2

end Chart

end CatLib.Frobenius.Pencil
