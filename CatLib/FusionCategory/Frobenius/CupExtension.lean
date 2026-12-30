/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:00:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereResidues

/-! # A scalar extension for the cup product

For a cocycle z and a perfect invariant form, extend the coefficient
space by a trivial line. A lift of another cocycle w to this extension
is precisely a choice of primitive for the scalar cup product. We will
detect a nonzero class by an obstruction to imposing the boundary
conditions on such a lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B V K : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V}

/-- A perfect bilinear form preserved by the coefficient action. -/
structure InvariantForm (α : Representation ℂ B V) where
  form : V ≃ₗ[ℂ] Module.Dual ℂ V
  invariant : ∀ b u v, form (α b u) (α b v) = form u v

namespace InvariantForm

variable (P : InvariantForm α) (z w : adicCocycles κ α)

def extension : Representation ℂ B (V × ℂ) where
  toFun b :=
    { toFun := fun x => (α b x.1, x.2 + P.form (eval b z) (α b x.1))
      map_add' := by
        rintro ⟨v,a⟩ ⟨u,b⟩
        simp only [Prod.mk_add_mk,map_add,Prod.mk.injEq,true_and]
        abel
      map_smul' := by
        rintro t ⟨v,a⟩
        simp [map_smul,mul_add] }
  map_one' := by
    apply LinearMap.ext
    rintro ⟨v,a⟩
    change (α 1 v,a + P.form (eval 1 z) (α 1 v)) = (v,a)
    rw [map_one,End.one_apply,eval_one,map_zero,LinearMap.zero_apply,add_zero]
  map_mul' := by
    intro b g
    apply LinearMap.ext
    rintro ⟨v,a⟩
    change (α (b*g) v,a + P.form (eval (b*g) z) (α (b*g) v)) =
      (α b (α g v),a + P.form (eval g z) (α g v) + P.form (eval b z) (α b (α g v)))
    rw [law,map_mul,End.mul_apply,map_add,LinearMap.add_apply,P.invariant,add_assoc]

theorem extension_trivial {b : B} (h : α b = 1) (e : eval b z = 0) :
    P.extension z b = 1 := by
  apply LinearMap.ext
  rintro ⟨v,a⟩
  change (α b v,a+P.form (eval b z) (α b v)) = (v,a)
  rw [h,e,map_zero,LinearMap.zero_apply,add_zero]
  rfl

theorem continuous_extension [FiniteDimensional ℂ V] (c : PlaceContinuous κ α) :
    PlaceContinuous κ (P.extension z) := by
  apply PlaceContinuous.operator
  rintro ⟨v,a⟩
  have u := c.map (LinearMap.applyₗ v)
  have t := ((adicCocycles.continuous z).map P.form.toLinearMap).apply u
  have d := (u.map (LinearMap.inl ℂ V ℂ)).add
    (((PlaceContinuous.const a).add t).map (LinearMap.inr ℂ V ℂ))
  simpa only [inl_apply,inr_apply,Prod.mk_add_mk,add_zero,zero_add] using! d

/-- A primitive for the scalar cup product on the geometric group. -/
def Primitive (b : B → ℂ) : Prop :=
  ∀ g h, b (g*h) = b g + b h + P.form (eval g z) (α g (eval h w))

variable {z}

def project (y : adicCocycles κ (P.extension z)) : adicCocycles κ α :=
  ⟨⟨fun g => (eval g y).1,(groupCohomology.mem_cocycles₁_iff _).mpr
    (fun g h => congrArg Prod.fst (law y g h))⟩,
    (adicCocycles.continuous y).map (LinearMap.fst ℂ V ℂ)⟩

theorem primitive (y : adicCocycles κ (P.extension z)) :
    P.Primitive z (P.project y) (fun g => (eval g y).2) := by
  intro g h
  dsimp only
  rw [law]
  change (eval h y).2 + P.form (eval g z) (α g (eval h y).1) + (eval g y).2 =
    (eval g y).2 + (eval h y).2 + P.form (eval g z) (α g (eval h y).1)
  abel

theorem project_eval (y : adicCocycles κ (P.extension z)) (g : B) :
    eval g (P.project y) = (eval g y).1 := rfl

variable {I : Type} [Finite I] {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
  (S : SpherePresentation I B p) [T2Space B] [FiniteDimensional ℂ V]

include S in
theorem has_primitive (hp : ℓ.Coprime p) (c : PlaceContinuous ι.toRingHom α)
    (u v : adicCocycles ι.toRingHom α) : ∃ b, P.Primitive u v b := by
  obtain ⟨y,h⟩ := S.assign hp (P.continuous_extension u c) (fun i => (eval (S.gen i) v,0))
  have e : P.project y = v :=
    S.ext (fun i => congrArg Prod.fst (h i))
  rw [← e]
  exact ⟨_,P.primitive y⟩

end InvariantForm

end CatLib.Frobenius.External.Companion
