/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:34:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicCohomology

/-! # Cocycles and coboundaries over an adic coefficient field

Make the exact sequence from invariant vectors to first cohomology
explicit. The vector spaces are complex, with continuity tested after
an embedding of the coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module groupCohomology
set_option backward.isDefEq.respectTransparency false

variable {B V K : Type} [Group B] [TopologicalSpace B] [AddCommGroup V] [Module ℂ V]
  [NormedField K] {κ : ℂ →+* K} {α : Representation ℂ B V}

namespace adicCocycles

def eval (x : B) : adicCocycles κ α →ₗ[ℂ] V where
  toFun z := z.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[ext] theorem ext {z w : adicCocycles κ α} (h : ∀ x, eval x z = eval x w) : z = w :=
  Subtype.ext (Subtype.ext (funext h))

theorem law (z : adicCocycles κ α) (g h : B) :
    eval (g*h) z = α g (eval h z) + eval g z :=
  (mem_cocycles₁_iff z.val).mp z.val.property g h

theorem eval_one (z : adicCocycles κ α) : eval 1 z = 0 := cocycles₁_map_one _

theorem continuous (z : adicCocycles κ α) : PlaceContinuous κ (fun g => eval g z) := z.property

variable (κ α) in
def mkClass : adicCocycles κ α →ₗ[ℂ] adicH1 κ α where
  toFun z := ⟨H1π _ z.val,z.val,z.property,rfl⟩
  map_add' z w := Subtype.ext (map_add (H1π (Rep.of α)).hom z.val w.val)
  map_smul' a z := Subtype.ext (map_smul (H1π (Rep.of α)).hom a z.val)

theorem onto : Function.Surjective (mkClass κ α) := by
  rintro ⟨_,z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,rfl⟩

theorem class_zero (z : adicCocycles κ α) :
    mkClass κ α z = 0 ↔ ∃ v : V, ∀ g, α g v - v = eval g z := by
  rw [Subtype.ext_iff]
  change H1π (Rep.of α) z.val = 0 ↔ _
  rw [H1π_eq_zero_iff]
  exact ⟨fun ⟨v,h⟩ => ⟨v,congrFun h⟩,fun ⟨v,h⟩ => ⟨v,funext h⟩⟩

def delta (c : PlaceContinuous κ α) : V →ₗ[ℂ] adicCocycles κ α where
  toFun v := ⟨⟨fun x => α x v - v,(mem_cocycles₁_iff _).mpr (by
    intro g h
    change α (g*h) v - v = α g (α h v - v) + (α g v - v)
    rw [map_mul,End.mul_apply,map_sub]
    abel)⟩,(c.map (LinearMap.applyₗ v)).sub (.const v)⟩
  map_add' u v := by
    apply ext
    intro g
    change α g (u+v) - (u+v) = α g u - u + (α g v - v)
    rw [map_add]
    abel
  map_smul' a u := by
    apply ext
    intro g
    change α g (a • u) - a • u = a • (α g u - u)
    rw [map_smul,smul_sub]

variable (c : PlaceContinuous κ α)

@[simp] theorem eval_delta (v : V) (g : B) : eval g (delta c v) = α g v - v := rfl

theorem delta_zero (v : V) : delta c v = 0 ↔ v ∈ α.invariants := by
  rw [Representation.mem_invariants]
  exact ⟨fun e g => sub_eq_zero.mp (by rw [← eval_delta c,e,map_zero]),
    fun h => ext fun g => by rw [eval_delta,h,sub_self,map_zero]⟩

theorem exact_class (z : adicCocycles κ α) :
    mkClass κ α z = 0 ↔ ∃ v, delta c v = z := by
  rw [class_zero]
  exact ⟨fun ⟨v,h⟩ => ⟨v,ext h⟩,fun ⟨v,h⟩ => ⟨v,fun g => congrArg (eval g) h⟩⟩

theorem finite_of_dense [FiniteDimensional ℂ V] {G : Type} [Group G] [Group.FG G]
    {s : G →* B} (d : DenseRange s) : FiniteDimensional ℂ (adicCocycles κ α) := by
  let f : adicCocycles κ α →ₗ[ℂ] cocycles₁ (Rep.of (pull α s)) :=
    { toFun := fun z => ⟨fun g => eval (s g) z,(mem_cocycles₁_iff _).mpr
        fun g h => by rw [map_mul s]; exact law z (s g) (s h)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have := finite_cocycles (Rep.of (pull α s))
  exact Module.Finite.of_injective f fun z w h =>
    ext ((continuous z).dense_ext (continuous w) d fun g =>
      congrArg (fun t : cocycles₁ (Rep.of (pull α s)) => t.val g) h)

end adicCocycles
end CatLib.Frobenius.External.Companion
