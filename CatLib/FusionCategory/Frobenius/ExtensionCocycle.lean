/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:30:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberGroup

/-! # Extension of an invariant class across a split group extension

Let M be the fiber, B the total group and Q the base. The value of the
extended cocycle is uniquely specified by its coboundary on M and its
projection to the M-invariants. This gives a continuous construction
even when the group is infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M B Q V K : Type} [Group M] [Group B] [Group Q]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {α : Representation ℂ B V}
variable [CompactSpace M] [T2Space B] [IsTopologicalGroup B]

namespace FiberGroup

variable (S : FiberGroup i q) (c : PlaceContinuous κ α)

local notation "β" => pull α i
local notation "E" => S.toNormalInclusion.coefficients α
omit [CompactSpace M] [T2Space B] [IsTopologicalGroup B] in
include S c in
theorem fiber_cont : PlaceContinuous κ (pull α i) := c.comp S.continuous

local notation "c₀" => S.fiber_cont c


private theorem recover {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (d : V →ₗ[ℂ] Z) (P : End ℂ V) (inj : Function.Injective (d.prod P)) :
    ∃ T : Z × V →ₗ[ℂ] V, T ∘ₗ d.prod P = LinearMap.id :=
  (d.prod P).exists_leftInverse_of_injective (ker_eq_bot.mpr inj)

private theorem solution {P : End ℂ V}
    (m : ∀ v, P v ∈ (β).invariants) (f : ∀ v ∈ (β).invariants, P v = v)
    (z : adicCocycles κ β) (h : mkClass κ β z ∈ ((E).h1 c₀).invariants) :
    ∃ T : adicCocycles κ β × V →ₗ[ℂ] V,
      Function.Injective ((delta c₀).prod P) ∧
      ∀ b, let w := T ((E).z1 κ b z - z, P (eval (S.left b) z))
           delta c₀ w = (E).z1 κ b z - z ∧ P w = P (eval (S.left b) z) := by
  let L := (delta c₀).prod P
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v e
    have d : delta c₀ v = 0 := congrArg Prod.fst e
    exact (f v ((delta_zero c₀ v).mp d)).symm.trans (congrArg Prod.snd e)
  obtain ⟨T,hT⟩ := recover (Z := adicCocycles κ β) (delta c₀) P inj
  refine ⟨T,inj,?_⟩
  intro b
  have zero : mkClass κ β ((E).z1 κ b z - z) = 0 := by
    rw [map_sub (mkClass κ β),← (E).h1_class c₀, h b,sub_self]
  obtain ⟨v,hv⟩ := (exact_class c₀ _).mp zero
  let u := v - P v + P (eval (S.left b) z)
  have eq : L u = ((E).z1 κ b z - z, P (eval (S.left b) z)) := by
    apply Prod.ext
    · change delta c₀ (v - P v + P _) = _
      rw [map_add,map_sub, (delta_zero c₀ _).mpr (m _), (delta_zero c₀ _).mpr (m _),
        add_zero,hv]
      apply adicCocycles.ext
      intro x
      exact sub_zero (eval x ((E).z1 κ b z - z))
    change P (v - P v + P _) = _
    rw [map_add,map_sub,f _ (m _), f _ (m _), sub_self,zero_add]
  have j : L (T ((E).z1 κ b z - z, P (eval (S.left b) z))) =
      ((E).z1 κ b z - z, P (eval (S.left b) z)) := by
    rw [← eq,show T (L u) = u from DFunLike.congr_fun hT u]
  exact ⟨congrArg Prod.fst j,congrArg Prod.snd j⟩

private theorem projected {P : End ℂ V} (m : ∀ v, P v ∈ (β).invariants)
    (e : ∀ b v, P (α b v) = α b (P v))
    (z : adicCocycles κ β) (b : B) (v : V) (d : delta c₀ v = (E).z1 κ b z - z)
    (x : M) : P (eval (S.action b x) z) = α b (P (eval x z)) := by
  have a : P (eval (S.action b x) (delta c₀ v)) = 0 := by
    change P (α (i _) v - v) = 0
    rw [map_sub,e,show α (i (S.action b x)) (P v) = P v from m v _,sub_self]
  rw [d] at a
  change P (eval (S.action b x) ((E).z1 κ b z) - eval (S.action b x) z) = 0 at a
  rw [CoefficientAction.z1_apply,
    NormalInclusion.coefficients_act,← MulAut.mul_apply,← map_mul,inv_mul_cancel,
    map_one,map_sub,e] at a
  exact (sub_eq_zero.mp a).symm

private theorem continuous_solution {X Y : Type} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] (T : Y × V →ₗ[ℂ] V) {u : X → Y} {v : X → V}
    (d : PlaceContinuous κ u) (z : Y) (p : PlaceContinuous κ v) :
    PlaceContinuous κ (fun x => T (u x - z,v x)) := by
  have e : (fun x => T (u x - z,v x)) = fun x =>
      (T ∘ₗ inl ℂ Y V) (u x - z) + (T ∘ₗ inr ℂ Y V) (v x) := by
    funext x
    change T _ = T (_,0) + T (0,_)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  rw [e]
  exact ((d.sub (.const z)).map _).add (p.map _)

private theorem coboundary_law (z : adicCocycles κ β) (w : B → V)
    (d : ∀ b, delta c₀ (w b) = (E).z1 κ b z - z) (a b : B) :
    delta c₀ (w (a*b)) = delta c₀ (α a (w b) + w a) := by
  have D (g) : delta c₀ (w g) + z = (E).z1 κ g z := by
    rw [d]
    apply adicCocycles.ext
    intro x
    exact sub_add_cancel (eval x ((E).z1 κ g z)) (eval x z)
  suffices delta c₀ (w (a*b)) + z = delta c₀ (α a (w b) + w a) + z from by
    apply adicCocycles.ext
    intro x
    have y := congrArg (eval x) this
    rw [map_add,map_add] at y
    exact add_right_cancel y
  rw [D,map_mul,End.mul_apply,← D b,map_add,map_add,← (E).z1_delta,add_assoc,D]

/-- Every invariant first cohomology class of a fiber extends. The
representative can be chosen to restrict to the original cocycle. -/
theorem extend_with_projection [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicCocycles κ β)]
    {P : End ℂ V}
    (m : ∀ v, P v ∈ (β).invariants) (f : ∀ v ∈ (β).invariants, P v = v)
    (e : ∀ b v, P (α b v) = α b (P v))
    (z : adicCocycles κ β) (h : mkClass κ β z ∈ ((E).h1 c₀).invariants) :
    ∃ y : adicCocycles κ α, ∀ m, eval (i m) y = eval m z := by
  obtain ⟨T,inj,t⟩ := S.solution c m f z h
  let w := fun b => T ((E).z1 κ b z - z, P (eval (S.left b) z))
  have d (b) : delta c₀ (w b) = (E).z1 κ b z - z := (t b).1
  have p (b) : P (w b) = P (eval (S.left b) z) := (t b).2
  have cont : PlaceContinuous κ w :=
    continuous_solution T ((E).continuous_z1 c z) z
      (((adicCocycles.continuous z).comp S.left_continuous).map P)
  have coc (a b : B) : w (a*b) = α a (w b) + w a := by
    apply inj
    apply Prod.ext
    · exact S.coboundary_law c z w d a b
    change P (w (a*b)) = P (α a (w b) + w a)
    rw [map_add,e,p,p,p,S.left_mul,law,map_add,S.projected c m e z a _ (d a)]
    change P (α (i _) _) + _ = _
    rw [e,show α (i (S.action a (S.left b))) (P (eval (S.left a) z)) = P _ from m _ _,add_comm]
  refine ⟨⟨⟨w,(groupCohomology.mem_cocycles₁_iff _).mpr coc⟩,cont⟩,fun x => ?_⟩
  change w (i x) = eval x z
  apply inj
  apply Prod.ext
  · exact (d (i x)).trans (S.inner_change c₀ x z)
  exact (p (i x)).trans (by rw [S.left_incl]; try rfl)

theorem extend [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicCocycles κ β)]
    (hP : InvariantProjections α)
    (z : adicCocycles κ β) (h : mkClass κ β z ∈ ((E).h1 c₀).invariants) :
    ∃ y : adicCocycles κ α, ∀ m, eval (i m) y = eval m z := by
  obtain ⟨P,m,f,e⟩ := S.projections hP
  exact S.extend_with_projection c m f e z h

end FiberGroup

end CatLib.Frobenius.External.Companion
