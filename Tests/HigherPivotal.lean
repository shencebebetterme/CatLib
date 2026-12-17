/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:12:51 +08:00
-/
import CatLib.TwoCategory.StateSum.Pivotal.Examples
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite

/-! Standalone clients of the higher trace calculus. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.StateSum
namespace HigherPivotalTests

section Abstract
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyFiniteSemisimple k B] (P : Planar B)
  {X Y Z : B} {f g : X ⟶ Y}

include k in
example [SimpleObject X] (u : f ⟶ g) (hu : u ≠ 0) :
    ∃ v : g ⟶ f, (P.dual g).left (v ≫ u) = 𝟙 (𝟙 X) :=
  (P.dual g).exists_return k u hu

variable [Bicategory.Strict B] {G : Gray.MonoidStructure B} [SimpleObject G.unit]
    (lin : Gray.TensorLinear k G) (S : Surface G)

include lin in
example (d : G.DualPair X Z) : (bend d Y).IsEquivalence := bend_isEquivalence k lin d Y

example (d : G.DualPair X Z) (u : f ⟶ g)
    (h : ∀ v : g ⟶ f, (P.front k lin d Y).tr f (u ≫ v) = 0) : u = 0 := by
  change u ∈ (⊥ : Submodule k (f ⟶ g))
  rw [← P.radical_front k lin d f g]
  exact h

example [SimpleObject Y] (h : Y ⟶ Z) :
    S.dim k lin (f ≫ h) = S.dim k lin f * S.dim k lin h / S.dim k lin (𝟙 Y) :=
  S.dim_comp k lin f h

example (hs : S.Spherical) (u : f ⟶ f) : S.front u = S.back u := S.spherical_iff.mp hs u

end Abstract

section Deloop
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C)
local notation "I" => MonoidalSingleObj.star C

example (h : p.IsTraceSpherical) (f : I ⟶ I) (u : f ⟶ f) :
    ((deloop p).dual f).left u = ((deloop p).dual f).right u :=
  (deloop_trace_iff p).mpr h u
end Deloop

section Pointed
abbrev S₃ := Equiv.Perm (Fin 3)
abbrev Scalars := (ZMod 5)ˣ

example : (Skeleton.surface S₃ Scalars).FourClosures := Skeleton.fourClosures _ _

example (a : Scalars) (x : Pointed.Pentagon.Vertex S₃ Scalars) :
    ((Skeleton.surface S₃ Scalars).front (f := 𝟙 x) a : Scalars) = a :=
  Skeleton.front (f := 𝟙 x) a

example (M : Pointed.Pentagon.Model S₃ Scalars) (g : FieldData (Fin 5) S₃) :
    ((Skeleton.surface S₃ Scalars).back (Skeleton.coupon M g ⟨id,false⟩) : Scalars) =
      (M.scalar (g 0 1) (g 1 2) (g 2 3) (g 3 4))⁻¹ :=
  Skeleton.back_coupon M g ⟨id,false⟩
end Pointed
end HigherPivotalTests

#print axioms Ambi.cup
#print axioms Ambi.cap
#print axioms Ambi.sew
#print axioms Ambi.exists_return
#print axioms Planar.hasAdjoints
#print axioms Planar.cyclic_left
#print axioms Planar.cyclic_right
#print axioms Planar.radical
#print axioms Ambi.Comparison.left
#print axioms Ambi.comp_left
#print axioms Ambi.comp_right
#print axioms Ambi.map_left
#print axioms Compatible.rotate
#print axioms unfold_bend
#print axioms bend_unfold
#print axioms bend_isEquivalence
#print axioms Planar.front_apply
#print axioms Planar.radical_front
#print axioms Planar.dimension_ne_zero
#print axioms Planar.sphere_ne_zero
#print axioms fusion_trace
#print axioms Surface.spherical_iff
#print axioms Surface.trace_back
#print axioms Surface.radical
#print axioms Surface.fourClosures_iff
#print axioms Surface.cap_iterated
#print axioms Surface.evaluate_target
#print axioms Ambi.comp_horizontal
#print axioms Surface.cut
#print axioms Surface.dim_comp
#print axioms Surface.dim_comp_right
#print axioms trace_id_simples
#print axioms Surface.dim_additive
#print axioms Surface.dim_fusion
#print axioms deloop_left
#print axioms deloop_right
#print axioms deloop_trace_iff
#print axioms Skeleton.surface
#print axioms Skeleton.fourClosures
#print axioms Skeleton.closed_iff_cocycle
#print axioms Skeleton.front_coupon
#print axioms Skeleton.back_coupon
#print axioms Skeleton.network_append
#print axioms Skeleton.network_eq
#print axioms Skeleton.Z_eq_network
