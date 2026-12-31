/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:40:25 +08:00
-/
import integrations.gln.ArcIndex
import CatLib.FusionCategory.Frobenius.TameSubfield

/-! # Integer orders on the unramified subfield of the geometric line -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Specialization External.Companion.Specialization.Axis
open HE FunctionFieldLFunctionRoots₂ Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

theorem comap_le {E Ω : Type} [Field E] [Field Ω] (V : ValuationSubring Ω) (f : E →+* Ω)
    {x y : E} (h : (V.comap f).valuation x ≤ (V.comap f).valuation y) :
    V.valuation (f x) ≤ V.valuation (f y) := by
  obtain ⟨a,e⟩ := ((V.comap f).valuation_le_iff _ _).mp h
  exact (V.valuation_le_iff _ _).mpr ⟨⟨f a.val,a.2⟩,by
    change f a.val * f y = f x
    rw [← map_mul,e]⟩

open IntermediateField

variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra (RatFunc k) Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]
    {V : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
theorem geometric_orders (v : V.comap (algebraMap (RatFunc k) Ω) = (line (some (0:k))).val) :
    IntegralOrders (RatFunc k) V (coord k Ω) := by
  intro x sep fixed nz
  let F := adjoin (RatFunc k) {x}
  let _ := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc k) F := adjoin.finiteDimensional sep.isIntegral
  have : Algebra.IsSeparable (RatFunc k) F :=
    (isSeparable_adjoin_simple_iff_isSeparable _ _).mpr sep
  let U := V.comap (algebraMap F Ω)
  have l : U.comap (algebraMap (RatFunc k) F) = (line (some (0:k))).val := by
    rw [ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq,v]
  let w : HPlace k F := ⟨U,fun c => by
      have m := (line (some (0:k))).property.1 c
      rw [← l] at m
      exact m,
    fun e => (line (some (0:k))).property.2 (by rw [← l,e]; rfl)⟩
  obtain ⟨d,b,_,unr,_⟩ := ramificationFromInertia_and_conjugacy.1 p Fact.out k
    F Ω V w (line (some 0)) rfl l
  have one : d = 1 := by
    apply unr
    intro σ h a
    rintro ⟨z,hz⟩
    change σ z = z
    change z ∈ adjoin (RatFunc k) {x} at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem _ m => obtain rfl := Set.mem_singleton_iff.mp m; exact fixed ⟨σ,h,a⟩
    | algebraMap c => exact σ.commutes c
    | add _ _ _ _ u v => rw [map_add,u,v]
    | mul _ _ _ _ u v => rw [map_mul,u,v]
    | inv _ _ u => rw [map_inv₀,u]
  obtain ⟨s,hs⟩ := unif (curve k F) w
  have u := b.2 _ s (finite_unif 0) hs
  rw [one,pow_one,map_zero,sub_zero] at u
  let y : F := ⟨x,mem_adjoin_simple_self _ _⟩
  have ny : y ≠ 0 := fun e => nz (congrArg Subtype.val e)
  let r := divisor (curve k F) y w
  refine ⟨r,?_⟩
  have e : U.valuation y = U.valuation (coord k F ^ r) := by
    rw [map_zpow₀,show U.valuation (coord k F) = U.valuation s from u]
    exact principal (curve k F) ny w s hs
  have eq := le_antisymm (comap_le V (algebraMap F Ω) e.le) (comap_le V (algebraMap F Ω) e.ge)
  rw [map_zpow₀,coord,← IsScalarTower.algebraMap_apply,map_zpow₀] at eq
  rw [pow_one]
  exact eq

end CatLib.Frobenius.Gln.TameLine
