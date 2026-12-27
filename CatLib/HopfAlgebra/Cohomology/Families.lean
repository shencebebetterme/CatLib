/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:09:05 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.TensorPeriods
public import CatLib.HopfAlgebra.Cohomology.Periodic

/-! # Finite cohomology from several periods

The middle terms of one exact cycle need not be projective. It suffices
that tensoring with middle terms of further cycles leads to projective
modules. A single finite proof for the trivial representation works
simultaneously for all finite-dimensional coefficient modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory MonoidalCategory ModuleRep YonedaAlgebra GradedChain
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [Small.{u} H]
    {ι : Type*} (s : ι → TwoStep (𝟙_ (Diagonal k H)))

/-- Close finite projectives under retracts and the two middle terms test.
All tensor products use the given Hopf algebra action. -/
inductive Resolves : Diagonal k H → Prop
  | projective (X : Diagonal k H) [Projective X]
      [FiniteDimensional k ((Diagonal.forget k H).obj X)] : Resolves X
  | retract {P X} (p : P ⟶ X) (i : X ⟶ P) (e : i ≫ p = 𝟙 X) : Resolves P → Resolves X
  | step (j : ι) (X : Diagonal k H) :
      Resolves ((s j).P ⊗ X) → Resolves ((s j).Q ⊗ X) → Resolves X

theorem Resolves.reindex {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    {ι κ : Type*} {s : ι → TwoStep (𝟙_ (Diagonal k H))} (e : κ → ι)
    {X : Diagonal k H} (h : Resolves (s ∘ e) X) : Resolves s X := by
  induction h with
  | projective X => exact .projective X
  | retract p i e _ ih => exact .retract p i e ih
  | step j X _ _ a b => exact .step (e j) X a b

variable {s} {X : Diagonal k H} (M : Diagonal k H) [FiniteDimensional k ((Diagonal.forget k H).obj M)]

omit [Small.{u} H] in
theorem Resolves.tensor (h : Resolves s X) : Resolves s (X ⊗ M) := by
  induction h with
  | projective X =>
    let := Diagonal.projective_tensor X M
    let := Diagonal.finite_tensor X M
    exact .projective _
  | retract p i e _ ih =>
    exact .retract ((tensorRight M).map p) ((tensorRight M).map i)
      (by rw [← Functor.map_comp, e, (tensorRight M).map_id]; rfl) ih
  | step j X _ _ a b =>
    exact .step j _ (.retract (α_ _ X M).hom (α_ _ X M).inv (Iso.inv_hom_id _) a)
      (.retract (α_ _ X M).hom (α_ _ X M).inv (Iso.inv_hom_id _) b)

theorem Resolves.acc (h : Resolves s X) :
    Acc (operators k (periods k s M) X) := by
  induction h with
  | projective X =>
    let P : ModuleCat.{u} H := X
    let N : ModuleCat.{u} H := M
    let : FiniteDimensional k P :=
      inferInstanceAs (FiniteDimensional k ((Diagonal.forget k H).obj X))
    let : FiniteDimensional k N :=
      inferInstanceAs (FiniteDimensional k ((Diagonal.forget k H).obj M))
    let : FiniteDimensional k (X ⟶ M) := finite_hom k H P N
    exact acc_of_projective
  | retract p i e _ ih => exact acc_of_retract p i e ih
  | step j X _ _ a b => exact acc_tensor k s M j X a b

/-- Finite generation of both the cohomology algebra and its coefficient
modules from a finite family of tensor periods. -/
theorem of_periods [Finite ι] (h : Resolves s (𝟙_ (Diagonal k H))) :
    FiniteGeneration k H := by
  let U := Diagonal.forget k H
  let : FiniteDimensional k (U.obj (𝟙_ (Diagonal k H))) :=
    Module.Finite.equiv (Functor.Monoidal.εIso U).toLinearEquiv
  refine ⟨finiteType_of_acc (h.acc (𝟙_ (Diagonal k H))), ?_⟩
  intro N hn
  let M : Diagonal k H := N
  let : FiniteDimensional k (U.obj M) := hn
  have t := Resolves.retract (λ_ M).hom (λ_ M).inv (Iso.inv_hom_id _) (h.tensor M)
  exact generators_of_periods k s M (t.acc M)

/-- The trivial module resolves under finitely many two-step cycles. -/
def HasTensorPeriods (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → TwoStep (𝟙_ (Diagonal k H))),
    Resolves s (𝟙_ (Diagonal k H))

theorem HasTensorPeriods.finiteGeneration (h : HasTensorPeriods k H) :
    FiniteGeneration k H := by
  obtain ⟨_,_,_,hs⟩ := h
  exact of_periods hs

omit [Small.{u} H] in
theorem Resolves.iso {ι : Type*} {s : ι → TwoStep (𝟙_ (Diagonal k H))}
    {X Y : Diagonal k H} (h : Resolves s X) (e : X ≅ Y) : Resolves s Y :=
  .retract e.hom e.inv e.inv_hom_id h

omit [Small.{u} H] in
theorem HasTensorPeriods.of_periodic (s : TwoStep (trivial k H))
    [Projective s.P] [Projective s.Q] [FiniteDimensional k s.K] : HasTensorPeriods k H := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap k H)
  let : FiniteDimensional k (U.obj (trivial k H)) :=
    Module.Finite.equiv (Functor.Monoidal.εIso (Diagonal.forget k H)).toLinearEquiv
  let : FiniteDimensional k (U.obj s.K) := inferInstanceAs (FiniteDimensional k s.K)
  have fin {S : ShortComplex (ModuleCat.{u} k)} (e : S.ShortExact)
      (h : FiniteDimensional k S.X₁) (g : FiniteDimensional k S.X₃) : FiniteDimensional k S.X₂ :=
    Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e.exact)
      ((ModuleCat.epi_iff_surjective _).mp e.epi_g)
  let t : TwoStep (𝟙_ (Diagonal k H)) := s
  let : FiniteDimensional k ((Diagonal.forget k H).obj t.P) := fin (s.first.map_of_exact U)
    (inferInstanceAs (FiniteDimensional k (U.obj s.K)))
    (inferInstanceAs (FiniteDimensional k (U.obj (trivial k H))))
  let : FiniteDimensional k ((Diagonal.forget k H).obj t.Q) := fin (s.second.map_of_exact U)
    (inferInstanceAs (FiniteDimensional k (U.obj (trivial k H))))
    (inferInstanceAs (FiniteDimensional k (U.obj s.K)))
  let : Projective t.P := inferInstanceAs (Projective s.P)
  let : Projective t.Q := inferInstanceAs (Projective s.Q)
  refine ⟨Unit, inferInstance, fun _ => t, .step () _ ?_ ?_⟩
  · exact Resolves.iso (.projective t.P) (ρ_ t.P).symm
  · exact Resolves.iso (.projective t.Q) (ρ_ t.Q).symm

end CatLib.HopfCohomology
