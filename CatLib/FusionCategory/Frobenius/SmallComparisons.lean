/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:51:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedBoundary
public import CatLib.FusionCategory.Frobenius.FourSection
public import CatLib.FusionCategory.Frobenius.SmallOrdered
public import Mathlib.RepresentationTheory.Maschke

/-! # Both ordered comparisons at levels one and two

Finite monodromy groups have vanishing first cohomology over ℂ.
For finite ordered groups the zero section works on the entire chamber
and is compatible with every four-point system of representatives.
The moving subgroup itself can serve as the source in boundary detection.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open groupCohomology Boundary Sphere Disk.Cuts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Hodge

private def zeroIntegral {G : Type} [Group G] [Finite G] (B : Rep.{0} ℂ G) (U : Type) :
    Integral B U where
  path _ _ _ := 0
  compose _ _ _ _ _ _ := by rw [LinearMap.zero_apply,map_zero,zero_add]
  represents _ b := by
    obtain ⟨z,hz⟩ := (H1π_eq_zero_iff b).mp (finite_vanishing b)
    exact ⟨z,fun g => (sub_eq_zero.mpr (congrFun hz g).symm).symm⟩
  exact_zero _ _ _ _ _ := rfl

private theorem preserves_finite {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {B : Rep.{0} ℂ G} {C : Rep.{0} ℂ H} {U W : Type}
    (ω : Integral B U) (η : Integral C W) (e : W → U) (f : H →* G) (L : B →ₗ[ℂ] C) :
    Preserves ω η e f L := by
  intro b c _ i j g
  rw [ω.exact_zero b (finite_vanishing b),η.exact_zero c (finite_vanishing c),map_zero]

theorem standardChamber_finite {r : ℕ} (fin : ∀ n, Finite (Ordered r n))
    {V : Type} [AddCommGroup V] [Module ℂ V] (S : FourForms V r) : StandardChamber S := by
  intro m _ ρ _ p
  let : Finite (Ordered r m) := fin m
  let : Finite (Ordered r 4) := fin 4
  refine ⟨zeroIntegral _ _,?_⟩
  intro s x y e
  let f := p.edge r e
  let F := Multiplicative (ZMod 1)
  let ι := f.comp (MonoidHom.snd F (Ordered r 4))
  have ss : Representation.IsSemisimpleRepresentation (ρ.comp f) := by infer_instance
  refine ⟨ss,F,inferInstance,inferInstance,ι,fun _ => rfl,⟨?_⟩⟩
  exact {
    source := zeroIntegral _ _
    target := zeroIntegral _ _
    attach := preserves_finite _ _ _ _ _
    forget := preserves_finite _ _ _ _ _
    flat := fun _ _ => preserves_finite _ _ _ _ _
    stationary := fun _ _ _ => rfl }

end Hodge

namespace External

theorem orderedForms_small {r : ℕ} (hr : 0 < r) (le : r ≤ 2) : OrderedFormsAt r := by
  intro V _ _ _
  obtain ⟨S⟩ := Hodge.fourForms_nonempty hr V
  exact ⟨S,Hodge.standardChamber_finite (fun n => finite_ordered r n hr le) S⟩

theorem orderedBoundary_finite (n r : ℕ) [Finite (Ordered r n)] : OrderedBoundaryAt n r := by
  intro S _ _
  let P := orderedMoving (n := n) r 1 S
  refine ⟨P,inferInstance,P.subtype,Empty,fun _ => Unit,fun _ => inferInstance,
    fun i => i.elim,Subgroup.range_subtype P,?_,fun i => i.elim⟩
  exact fun _ _ _ b _ => finite_vanishing b

theorem orderedBoundary_small (n : ℕ) {r : ℕ} (hr : 0 < r) (le : r ≤ 2) :
    OrderedBoundaryAt n r := by
  let := finite_ordered r n hr le
  exact orderedBoundary_finite n r

theorem orderedForms_iff : OrderedForms ↔ ∀ r, 3 ≤ r → OrderedFormsAt r :=
  ⟨fun h r hr => h r (by omega),fun h r hr => by
    rcases le_or_gt 3 r with he|he
    · exact h r he
    · exact orderedForms_small hr (by omega)⟩

theorem orderedBoundary_iff : OrderedBoundary ↔ ∀ n r, 3 ≤ r → OrderedBoundaryAt n r :=
  ⟨fun h n r hr => h n r (by omega),fun h n r hr => by
    rcases le_or_gt 3 r with he|he
    · exact h n r he
    · exact orderedBoundary_small n hr (by omega)⟩

end External
end CatLib.Frobenius
