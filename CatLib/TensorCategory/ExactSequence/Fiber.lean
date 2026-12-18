/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:29:00 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.FiniteKernel
public import CatLib.CategoryTheory.Linear.SmallUnitHom
public import CatLib.FusionCategory.Trivialization
public import CatLib.TensorCategory.FiberFunctor

/-! # The fiber functor of the kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorExactSequence
open UnitHom.Small Functor.LaxMonoidal

variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [TensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)

local notation "J" => i ⋙ F
local notation "H" => UnitHom.Small.functor (C := D) k

/-- The coordinates are in the universe of the field. -/
abbrev fiber := (J) ⋙ (H)

@[instance_reducible] def fiberMonoidal : (fiber k (i := i) (F := F)).Monoidal := by
  let : IsIso (ε (H)) := isIso_unitMap k (IsTensorCategory.unit_scalars (C := D) (k := k))
  let : IsIso (ε ((J) ⋙ (H))) := by
    change IsIso (ε (H) ≫ (H).map (ε (J)))
    infer_instance
  let (X Y : B) : IsIso (μ ((J) ⋙ (H)) X Y) := by
    let : IsIso (μ (H) ((J).obj X) ((J).obj Y)) :=
      isIso_tensorator_of_sumOfUnits _ (s.trivial X) _
    change IsIso (μ (H) ((J).obj X) ((J).obj Y) ≫ (H).map (μ (J) X Y))
    infer_instance
  exact Functor.Monoidal.ofLaxMonoidal _

include s in
theorem fiber_exact (S : ShortComplex B) (e : S.ShortExact) :
    (S.map (fiber k (i := i) (F := F))).ShortExact := by
  let : Simple (𝟙_ D) := RingCategory.simpleUnit k
  have t : (S.map (J)).ShortExact :=
    IsTensorFunctor.exactSeq (k := k) _ (IsTensorFunctor.exactSeq (k := k) S e (F := i)) (F := F)
  let := t.epi_g
  let := (s.trivial S.X₂).split (LocallyFinite.finite_length (k := k) _) (S.map (J)).g
  let d := ShortComplex.Splitting.ofExactOfSection _ t.exact
    (section_ (S.map (J)).g) (IsSplitEpi.id _) t.mono_f
  exact (d.map (H)).shortExact

theorem isFiber :
    letI := s.fiberMonoidal k
    IsFiberFunctor k (fiber k (i := i) (F := F)) := by
  let := s.fiberMonoidal k
  refine ⟨⟨?_⟩,inferInstance,?_,?_,fun _ => UnitHom.Small.finite k _⟩
  · intro X Y f g e
    apply (J).map_injective
    apply (s.trivial X).ext
    intro p
    apply (coord k _).injective
    rw [← map_coord,← map_coord]
    exact ConcreteCategory.congr_hom e _
  · exact (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
      fun S h => ⟨(s.fiber_exact k S h).exact,(s.fiber_exact k S h).mono_f⟩
  · exact (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
      fun S h => ⟨(s.fiber_exact k S h).exact,(s.fiber_exact k S h).epi_g⟩

end TensorExactSequence
end CatLib
