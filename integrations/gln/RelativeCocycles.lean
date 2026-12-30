/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:27:40 +08:00
-/
import integrations.gln.RelativeSystems

/-! # Cocycles on the geometric fiber and continuous row cocycles

The geometric fiber group is the kernel of restriction to the
horizontal field after imposing the open inertia relations.
Extending by zero outside the kernel puts its cocycles in the
form required by the relative curve theorem.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 45000
open PushforwardCocycleRestriction PushforwardTraceFormula
variable {B : Type} [CommRing B] [IsDomain B]
    {G U : Type} [Group G] [Group U] [TopologicalSpace G] [TopologicalSpace U]
local notation "Γ" => FractionFieldGaloisGroup B
variable {V k : Type} [Field k] [Finite k] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "E₀" => PadicAlgCl ℓ
local notation "I₀" => Fin (finrank ℂ V)

structure RowMap (H : Subgroup Γ) (J : Set Γ) (i : G →* U) where
  t : Γ →* U
  s : H →* G
  cont : Continuous t
  geom : Continuous s
  surj : Function.Surjective s
  commute : ∀ x, t x.val = i (s x)
  generates : TameKernel 1 s {x | x.val ∈ J}

namespace RowMap

variable {H : Subgroup (FractionFieldGaloisGroup B)} {J : Set (FractionFieldGaloisGroup B)}
    {i : G →* U} (F : RowMap H J i)
    {ρ : Representation ℂ U V} (c : PlaceContinuous κ.toRingHom ρ)

local notation "β₀" => External.Companion.pull ρ i
local notation "Z₀" => adicCocycles κ.toRingHom (External.Companion.pull ρ i)

abbrev system : LadicGaloisSystem ℓ B :=
  rows (ρ := pull ρ F.t) (κ := κ) (c.comp F.cont)

theorem acts (x : H) (v : V) :
    vectorPlace V κ v ᵥ* M (F.system c) x.val⁻¹ = vectorPlace V κ (ρ (i (F.s x)) v) := by
  rw [← F.commute]
  exact row_action (ρ := pull ρ F.t) (κ := κ) (c.comp F.cont) _ _

abbrev RowSpace := CocycleSubmodule₃ (F.system c) H J

theorem ext {z y : F.RowSpace c} (h : ∀ g : H, z.val g.val = y.val g.val) : z = y := by
  apply Subtype.ext
  funext g
  by_cases m : g ∈ H
  · exact h ⟨g,m⟩
  rw [z.property.2.2 g (Or.inr m),y.property.2.2 g (Or.inr m)]

def lift (z : Z₀) : F.RowSpace c := by
  let f (g : H) := vectorPlace V κ (adicCocycles.eval (F.s g) z)
  let v := fun g : Γ => if m : g ∈ H then f ⟨g,m⟩ else 0
  have e (g : H) : v g.val = f g := dite_eq_left g.property
  refine ⟨v,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have u : (H : Set Γ).domRestrict v = f := funext e
    rw [u]
    exact (continuous_vectorPlace κ _).mpr
      ((adicCocycles.continuous z).comp F.geom)
  · intro g hg h hh
    let x : H := ⟨g,hg⟩
    let y : H := ⟨h,hh⟩
    change v (x*y).val = v x.val + v y.val ᵥ* M (F.system c) g⁻¹
    rw [e,e,e]
    unfold f
    rw [map_mul F.s,adicCocycles.law z,map_add (vectorPlace V κ),add_comm]
    exact congrArg (fun v => f x + v) (F.acts c x (adicCocycles.eval (F.s y) z)).symm
  intro g hg
  by_cases m : g ∈ H
  · let x : H := ⟨g,m⟩
    have u : F.s x = 1 := F.generates.kill x (hg.resolve_right (not_not.mpr m))
    change v x.val = 0
    rw [e]
    simp only [f,u,adicCocycles.eval_one,map_zero]
  exact dite_eq_right m

theorem lift_eval (z : Z₀) (g : H) : (F.lift c z).val g.val =
    vectorPlace V κ (adicCocycles.eval (F.s g) z) := dite_eq_left g.property

def liftMap : Z₀ →ₛₗ[(κ : ℂ →+* E₀)] F.RowSpace c where
  toFun := F.lift c
  map_add' z w := by
    apply F.ext c
    intro g
    change (F.lift c (z+w)).val g.val = (F.lift c z).val g.val + (F.lift c w).val g.val
    rw [F.lift_eval c (z+w) g,F.lift_eval c z g,F.lift_eval c w g,
      map_add (adicCocycles.eval (F.s g)),map_add (vectorPlace V κ)]
  map_smul' a z := by
    apply F.ext c
    intro g
    change (F.lift c (a • z)).val g.val = κ a • (F.lift c z).val g.val
    rw [F.lift_eval c (a • z) g,F.lift_eval c z g,map_smul (adicCocycles.eval (F.s g)),
      map_smulₛₗ (vectorPlace V κ)]
    rfl

theorem lift_injective : Function.Injective (F.liftMap c) := by
  intro z w h
  apply adicCocycles.ext
  intro g
  obtain ⟨g,rfl⟩ := F.surj g
  apply (vectorPlace V κ).injective
  rw [← F.lift_eval c z g,← F.lift_eval c w g]
  exact congrArg (fun z : F.RowSpace c => z.val g.val) h

variable [CompactSpace H] [T2Space G]

theorem lift_surjective : Function.Surjective (F.liftMap c) := by
  intro z
  let v := fun g : H => (vectorPlace V κ).symm (z.val g.val)
  have e (g : H) : vectorPlace V κ (v g) = z.val g.val := (vectorPlace V κ).apply_symm_apply _
  have t : PlaceContinuous κ.toRingHom v := by
    apply (continuous_vectorPlace κ v).mp
    simp only [e]
    exact z.property.1.comp_continuous continuous_subtype_val fun g => g.property
  have law (g h : H) : v (g*h) = pull β₀ F.s g (v h) + v g := by
    apply (vectorPlace V κ).injective
    change vectorPlace V κ (v (g*h)) = vectorPlace V κ (ρ (i (F.s g)) (v h) + v g)
    rw [e,map_add,← F.acts c g,e,e,add_comm]
    exact z.property.2.1 _ g.property _ h.property
  let y : adicCocycles κ.toRingHom (pull β₀ F.s) :=
    ⟨⟨v,(groupCohomology.mem_cocycles₁_iff _).mpr law⟩,t⟩
  have u : ∀ g ∈ F.s.ker, adicCocycles.eval g y = 0 := by
    refine F.generates.vanish (Nat.coprime_one_right _) y ?_
    intro g hg
    change (vectorPlace V κ).symm (z.val g.val) = 0
    rw [z.property.2.2 _ (Or.inl hg),map_zero]
  obtain ⟨w,h⟩ := adicCocycles.descend F.s F.geom F.surj y u
  refine ⟨w,F.ext c fun g => ?_⟩
  change (F.lift c w).val g.val = _
  rw [lift_eval,h]
  exact e g

def equiv : Z₀ ≃ₛₗ[(κ : ℂ →+* E₀)] F.RowSpace c :=
  LinearEquiv.ofBijective (F.liftMap c) ⟨F.lift_injective c,F.lift_surjective c⟩

theorem equiv_eval (z : Z₀) (g : H) : (F.equiv c z).val g.val =
    vectorPlace V κ (adicCocycles.eval (F.s g) z) := F.lift_eval c z g

end RowMap
end Relative
end CatLib.Frobenius.Gln
