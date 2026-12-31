/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:23:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TransportResidue

/-! # Reciprocal eigenclasses from local coboundaries

The distinguished point is unramified for the extension. At every other point we use the actual local coboundary relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q : ℕ} {a : A} {t : B}
  {l : ℂ}

namespace NormalInclusion

variable (N : NormalInclusion j) (P : InvariantForm ρ)

local notation "β" => pull ρ j
local notation "Q" => P.pullForm j
local notation "Z" => CoefficientAction.z1 κ (N.coefficients ρ)

variable (z : adicCocycles κ (pull ρ j))

theorem stable_local (c : PlaceContinuous κ ρ)
    (st : ∀ g ∈ D, N.action a g ∈ D)
    (scale : ∀ y ∈ localCocycles κ ((Q).extension (κ := κ) z) D,
      eval (N.action a t) y = (q : ℂ) • eval t y)
    (hz : (N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a (mkClass κ β z) =
      l • mkClass κ β z)
    {x : adicH1 κ β} {r : ℂ} (h : (x,r) ∈ (Q).localGraph (κ := κ) z D t) :
    ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a⁻¹ x, q*l*r) ∈
      (Q).localGraph (κ := κ) z D t := by
  obtain ⟨y,hy,ey,u⟩ := h
  change mkClass κ β ((Q).project y) = x at ey
  change eval t y = (0,r) at u
  rw [CoefficientAction.h1_class,← map_smul] at hz
  obtain ⟨v,hv⟩ := representatives (α := β) (κ := κ) (z := Z a z) (w := l • z) hz
  have prim := (Q).primitive_change ((Q).primitive y) (l := l) (z' := Z a z)
    (v := v) fun g => by rw [hv,map_smul]
  let b := fun g => l * (eval g y).2 - P.form v (eval g y).1
  have ct : PlaceContinuous κ b :=
    (((adicCocycles.continuous y).map (snd ℂ V ℂ)).map (l • (LinearMap.id : End ℂ ℂ))).sub
      (((adicCocycles.continuous y).map (fst ℂ V ℂ)).map (P.form v))
  have cp : (Q).Primitive (Z a z) ((Q).project y) b := by
    simpa only [b,InvariantForm.project_eval] using! prim
  have el := P.transport_primitive (a := a) (κ := κ) N (z := z) (y := (Q).project y) (b := b) cp
  have cpair : Continuous (fun g : B => (a,g)) := continuous_const.prodMk continuous_id
  have co := N.continuous_action.comp cpair
  have lift := (Q).of_primitive (κ := κ) (z := z) (w := Z a⁻¹ ((Q).project y))
    (b := fun g => b (N.action a g)) el (ct.comp (p := fun g => N.action a g) co)
  obtain ⟨w,e,hw⟩ := lift
  have value (g : B) : eval g w = (ρ a⁻¹ (eval (N.action a g) y).1,b (N.action a g)) := by
    rw [hw,CoefficientAction.z1_apply,inv_inv]
    rfl
  refine ⟨w,fun g m => ?_,?_,?_⟩
  · exact N.transport_local P z hv (value g) (hy _ (st g m))
  · dsimp only
    rw [e,← ey,CoefficientAction.h1_class]
  rw [value]
  simp [b,scale y hy,u,mul_left_comm,mul_assoc]

theorem reciprocal_local {S : Set B} (sub : S ⊆ D) (off : ∀ g ∈ S, β g = 1)
    [FiniteDimensional ℂ V]
    (c : PlaceContinuous κ ρ)
    (triv : (Q).extension (κ := κ) z t = 1)
    (loc : ∀ g ∈ D, ExactAt z g)
    (st : ∀ g ∈ D, N.action a g ∈ D)
    (scale : ∀ y ∈ localCocycles κ ((Q).extension (κ := κ) z) D,
      eval (N.action a t) y = (q : ℂ) • eval t y)
    (rel : ScalarRelation κ D t) (span : LocalSpan κ ((Q).extension (κ := κ) z) D t)
    (hz : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a)
      l (mkClass κ β z))
    [FiniteDimensional ℂ (vanishingClasses κ β S)] :
    ∃ x ∈ vanishingClasses κ β S, End.HasEigenvector
      ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a⁻¹) (q*l) x := by
  obtain ⟨y,m,r⟩ := (Q).local_unit z hz.2 span
  refine residue_eigenvector (R := (Q).localGraph (κ := κ) z D t)
    (by
      rintro _ _ ⟨w,m,e,_⟩
      refine ⟨(Q).project w,fun g hg => ?_,e⟩
      exact congrArg Prod.fst ((m _ (sub hg)).zero ((Q).extension_trivial z
        (off _ hg) ((loc _ (sub hg)).zero (off _ hg)))))
    (fun _ h => (Q).local_zero z rel (c.comp N.continuous) triv loc h)
    ⟨_,y,m,rfl,r⟩ (fun _ _ h => ?_)
  exact N.stable_local P z c st scale (End.mem_eigenspace_iff.mp hz.1) h

end NormalInclusion

end CatLib.Frobenius.External.Companion
