/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:58:23 +08:00
-/
module

public import CatLib.TensorCategory.FullSubquotients
public import CatLib.TensorCategory.Module.RightModuleTransport
public import CatLib.TensorCategory.Module.SimpleAlgebraDual

/-! # Simple modules under a fully faithful tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] [F.Full]
    (A : C) [MonObj A]

include k in
theorem mapAlgebra_subobject {M : RightModules A} {N : RightModules (F.obj A)}
    (f : N ⟶ (mapAlgebra F A).obj M) [Mono f] : (mapAlgebra F A).essImage N := by
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  have m : Mono f.f := (rightModuleMonad (F.obj A)).forget.map_mono f
  obtain ⟨X,⟨e⟩⟩ := IsTensorFunctor.essImage_of_mono k F (X:=M.A) f.f
  let r := actionOfIso (F.obj A) N.action e
  let P := ofAction (preimageAction F A ff r)
  refine ⟨P, ⟨Monad.Algebra.isoMk e ?_⟩⟩
  change e.hom ▷ F.obj A ≫ N.a = (Functor.LaxMonoidal.μ F X A ≫ F.map (ff.preimage _)) ≫ e.hom
  simp [r, actionOfIso, action, Category.assoc]

include k in
theorem simple_mapAlgebra (M : RightModules A) [Simple M] :
    Simple ((mapAlgebra F A).obj M) := by
  let G := mapAlgebra F A
  let ff := mapAlgebraFullyFaithful F A (Functor.FullyFaithful.ofFullyFaithful F)
  let : G.Faithful := ff.faithful
  let : G.Full := ff.full
  let : G.PreservesZeroMorphisms := ⟨by
    intro X Y
    exact Monad.Algebra.Hom.ext (F.map_zero X.A Y.A)⟩
  constructor
  intro N f m
  obtain ⟨P,⟨e⟩⟩ := mapAlgebra_subobject k F A f
  let u := G.preimage (e.hom ≫ f)
  have h : G.map u = e.hom ≫ f := G.map_preimage _
  have : Mono (G.map u) := h.symm ▸ inferInstance
  have : Mono u := G.mono_of_mono_map this
  rw [← isIso_comp_left_iff e.hom, ← h, isIso_iff_of_reflects_iso, Simple.mono_isIso_iff_nonzero]
  rw [ne_eq,ne_eq,not_iff_not,← G.map_eq_zero_iff,h,comp_eq_zero_iff_of_epi]

include k in
theorem simple_map_regular [Simple (regular A)] :
    Simple (regular (F.obj A)) :=
  simple_mapAlgebra k F A (regular A)

omit [IsAlgClosed k] in
theorem simple_bimodule (R : Mon C) [Simple (regular R.X)] :
    Simple ((Bimodule.toActionModules R R).obj (Bimod.regular R)) := by
  let U := (leftActionMonad (RightModules R.X) R.X).forget
  let : Simple (U.obj ((Bimodule.toActionModules R R).obj (Bimod.regular R))) :=
    inferInstanceAs (Simple (regular R.X))
  exact U.simple_of_simple_obj _

end CatLib.RightModules
