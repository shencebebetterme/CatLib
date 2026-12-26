/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finiteness and semisimplicity of the category of finitely generated modules, and the dual
numbers.
-/
public import Canon.Lemmas.TensorCat.FiniteModules.Basic
public import Canon.Lemmas.TensorCat.SemisimpleCofan
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
/-! # Finite and semisimple categories of finitely generated modules -/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace TensorCat.FiniteModules

section Finite

/-- Over a Noetherian ring, a module of finite length in the sense of Mathlib is an object
of finite length of the category of finitely generated modules. -/
theorem hasFiniteLength_of_isFiniteLength {R : Type u} [Ring R] [IsNoetherianRing R]
    (X : FGModuleCat.{v} R) (h : IsFiniteLength R X) : HasFiniteLength X :=
  induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step X h

variable (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- The category of finitely generated modules over a finite-dimensional algebra is a
locally finite linear abelian category. -/
theorem isLocallyFinite [Module.Finite k A] : IsLocallyFinite k (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := finite_hom k A
      hasFiniteLength := fun X =>
        hasFiniteLength_of_isFiniteLength X (isFiniteLength_of_fgModuleCat k A X) }

/-- The category of finitely generated modules over a finite-dimensional algebra is a
finite linear abelian category. -/
theorem isFiniteAbelian [Module.Finite k A] [Small.{v} A] :
    IsFiniteAbelian k (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact
    { toIsLocallyFinite := isLocallyFinite k A
      enoughProjectives := enoughProjectives
      finite_simples := finite_simples }

end Finite

section Semisimple

variable {R : Type u} [Ring R]

variable [IsNoetherianRing R]

/-- Over a Noetherian ring, a finitely generated module that is a semisimple object of the
category of finitely generated modules is a semisimple module. -/
theorem isSemisimpleModule_of_isSemisimpleObject (X : FGModuleCat.{v} R)
    (h : IsSemisimpleObject X) : IsSemisimpleModule R X := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := h.exists_cofan
  have hpt : IsSemisimpleModule R c.pt := by
    refine isSemisimpleModule_of_isSemisimpleModule_submodule'
      (p := fun j => LinearMap.range (c.inj j).hom.hom) (fun j => ?_) ?_
    · have hmono : Mono (c.inj j) := by
        have : IsSplitMono (c.inj j) := IsSplitMono.mk' ⟨cofanProj hc j, by simp⟩
        infer_instance
      have hsimple : IsSimpleModule R (S j) := (simple_iff_isSimpleModule _).1 (hS j)
      have := IsSimpleModule.congr
        (LinearEquiv.ofInjective (c.inj j).hom.hom (injective_of_mono (c.inj j))).symm
      infer_instance
    · let N : Submodule R c.pt := ⨆ j, LinearMap.range (c.inj j).hom.hom
      let q : c.pt ⟶ FGModuleCat.of R (c.pt ⧸ N) := FGModuleCat.ofHom N.mkQ
      have hq : q = 0 := Cofan.IsColimit.hom_ext hc _ _ fun j => by
        rw [comp_zero]
        ext x
        exact (Submodule.Quotient.mk_eq_zero N).2
          (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ x))
      rw [eq_top_iff]
      intro y _
      have hy : N.mkQ y = 0 :=
        congrArg (fun f : c.pt ⟶ FGModuleCat.of R (c.pt ⧸ N) => f.hom.hom y) hq
      exact (Submodule.Quotient.mk_eq_zero N).1 hy
  exact (FGModuleCat.isoToLinearEquiv e).isSemisimpleModule_iff.2 hpt

/-- Over a Noetherian ring, a finitely generated module that is a semisimple module is a
semisimple object of the category of finitely generated modules. -/
theorem isSemisimpleObject_of_isSemisimpleModule (X : FGModuleCat.{v} R)
    [IsSemisimpleModule R X] : IsSemisimpleObject X := by
  classical
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R X
  have hfin : ∀ i, Module.Finite R (S i) := fun i =>
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian (S i))
  let T : Fin n → FGModuleCat.{v} R := fun i => FGModuleCat.of R (S i)
  let b : Bicone T :=
    { pt := X
      π := fun i => FGModuleCat.ofHom
        ((DFinsupp.lapply (R := R) (M := fun i => S i) i) ∘ₗ e.toLinearMap)
      ι := fun i => FGModuleCat.ofHom
        (e.symm.toLinearMap ∘ₗ (DFinsupp.lsingle (R := R) (M := fun i => S i) i))
      ι_π := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [dite_eq_left rfl]
          ext x
          change (e (e.symm (DFinsupp.single i x)) i : X) = x
          rw [LinearEquiv.apply_symm_apply, DFinsupp.single_eq_same]
        · rw [dite_eq_right hij]
          ext x
          change (e (e.symm (DFinsupp.single i x)) j : X) = (0 : S j)
          rw [LinearEquiv.apply_symm_apply, DFinsupp.single_eq_of_ne (Ne.symm hij)] }
  refine .of_bicone
    ⟨n, T, b, fun i => (simple_iff_isSimpleModule _).2 (hS i), ⟨?_⟩, ⟨Iso.refl _⟩⟩
  refine isBilimitOfTotal b ?_
  ext y
  rw [sum_hom_apply]
  change ∑ j, e.symm (DFinsupp.single j (e y j)) = y
  have hsum : ∑ j, DFinsupp.single j (e y j) = e y := by
    refine DFinsupp.ext fun i => ?_
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [DFinsupp.single_eq_same]
    · intro j _ hji
      rw [DFinsupp.single_eq_of_ne hji.symm]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [← map_sum, hsum, LinearEquiv.symm_apply_apply]

/-- Over a Noetherian ring, the category of finitely generated modules is semisimple
exactly when the ring is semisimple. -/
theorem isSemisimple_iff_isSemisimpleRing [Small.{v} R] :
    IsSemisimple (FGModuleCat.{v} R) ↔ IsSemisimpleRing R := by
  constructor
  · intro h
    have hfin : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv (Shrink.linearEquiv R R).symm
    have := isSemisimpleModule_of_isSemisimpleObject (FGModuleCat.of R (Shrink.{v} R))
      (h.isSemisimpleObject _)
    exact (Shrink.linearEquiv R R).isSemisimpleModule_iff.1 this
  · intro h
    exact ⟨fun X => isSemisimpleObject_of_isSemisimpleModule X⟩

end Semisimple

section DualNumber

open DualNumber

end DualNumber

end TensorCat.FiniteModules
