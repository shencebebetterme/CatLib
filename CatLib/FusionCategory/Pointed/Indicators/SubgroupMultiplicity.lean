/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:14:17 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.SubgroupMaps

/-! # Multiplicity of the Morita image by subgroup averaging -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Fintype G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} {P : SubgroupDatum h} (X : Center (TwistedGradedVec ω h)) (M : Bimod P.alg P.alg)

def inverseCharacter (a : G) (x : P.H) : k :=
  if p : a*x.val=x.val*a then LinearMap.trace k _ (transport M x p).symm.toLinearMap else 0

/-- Fixed degrees of `x` contribute `χ_X(a,x) χ_M⁻(a,x)` to the trace. -/
theorem trace_act (x : P.H) :
    LinearMap.trace k _ (act X M x) =
      ∑ a, fluxCharacter X a x.val * inverseCharacter M a x := by
  let V (a : G) := X.1.obj.obj ⟨a⟩ →ₗ[k] M.X.obj.obj ⟨a⟩
  let (a : G) : Module.Finite k (X.1.obj.obj ⟨a⟩) := X.1.property.2 a
  let (a : G) : Module.Finite k (M.X.obj.obj ⟨a⟩) := M.X.property.2 a
  rw [trace_pi_blocks V]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold fluxCharacter inverseCharacter
  split
  · rename_i p
    refine trace_hom_composition _ _ _ ?_
    intro f v
    apply (transport M x p).injective
    change transport M x p (act X M x (Pi.single a f) a v) =
      transport M x p ((transport M x p).symm (f (centralTransport X x.val p v)))
    rw [act_apply, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  · rename_i p
    have ne : rightConjugation x.val a ≠ a := fun e =>
      p ((ConjugationAction.target_eq a x.val).trans (congrArg (x.val * ·) e))
    have zero : (LinearMap.proj a) ∘ₗ (act X M x ∘ₗ LinearMap.single k V a) = 0 := by
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro v
      change act X M x (Pi.single a f) a v = 0
      apply (transport M x (ConjugationAction.target_eq a x.val)).injective
      rw [act_apply, Pi.single_eq_of_ne ne, map_zero]
      rfl
    rw [zero, map_zero, zero_mul]

variable [Preadditive (Bimod P.alg P.alg)] [Linear k (Bimod P.alg P.alg)]
    [(Bimod.forget P.alg (B := P.alg)).Additive] [(Bimod.forget P.alg (B := P.alg)).Linear k]

def components : (translation k P.alg X ⟶ M) →ₗ[k] Maps X M :=
  (graded X M).comp (translation.restrict k X M)

theorem components_injective : Function.Injective (components X M) := by
  intro f g e
  apply translation.restrict_injective k X M
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  exact LinearMap.congr_fun (congrFun e a) v

theorem mem_range_iff (f : Maps X M) :
    f ∈ LinearMap.range (components X M) ↔ ∀ x, act X M x f = f := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (central_iff X M _).mp ((translation.range_restrict k X M _).mp ⟨g,rfl⟩)
  · intro hf
    let z : X.1 ⟶ M.X := ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ => ModuleCat.ofHom (f a))
    obtain ⟨g,hg⟩ := (translation.range_restrict k X M z).mpr ((central_iff X M z).mpr hf)
    exact ⟨g, congrArg (graded X M) hg⟩

/-- The Reynolds operator `|H|⁻¹ ∑ x, (x ⋅ −)` on graded maps. -/
def average : Module.End k (Maps X M) := (Fintype.card P.H : k)⁻¹ • ∑ x, act X M x

theorem average_isProj (hc : (Fintype.card P.H : k) ≠ 0) :
    LinearMap.IsProj (LinearMap.range (components X M)) (average X M) := by
  constructor
  · intro f
    rw [mem_range_iff]
    intro x
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, act_mul]
    exact congrArg (fun v : Maps X M => (Fintype.card P.H : k)⁻¹ • v)
      (Equiv.sum_comp (Equiv.mulLeft x) (fun y => act X M y f))
  · intro f hf
    rw [mem_range_iff] at hf
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, hf, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hc]

/-- The character pairing on commuting pairs computes the categorical Hom dimension
when `|H|` is invertible in `k`. The formula uses inverse transport and works
without any unitarity hypothesis. -/
theorem multiplicity (hc : (Fintype.card P.H : k) ≠ 0) :
    (Module.finrank k (translation k P.alg X ⟶ M) : k) =
      (∑ a, ∑ x : P.H, fluxCharacter X a x.val * inverseCharacter M a x) / Fintype.card P.H := by
  let (a : G) : Module.Finite k (X.1.obj.obj ⟨a⟩) := X.1.property.2 a
  let (a : G) : Module.Finite k (M.X.obj.obj ⟨a⟩) := M.X.property.2 a
  rw [(LinearEquiv.ofInjective _ (components_injective X M)).finrank_eq,
    ← (average_isProj X M hc).trace, average, map_smul, map_sum, smul_eq_mul]
  simp_rw [trace_act]
  rw [Finset.sum_comm, div_eq_inv_mul]


end CatLib.GroupIndicator.SubgroupMaps
