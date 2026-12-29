/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:12:26 +08:00
-/
module

public import CatLib.TensorCategory.Center.Intertwining
public import CatLib.TensorCategory.Module.ActionConjugation
public import CatLib.TensorCategory.Center.InductionInjectivity
public import CatLib.TensorCategory.Module.MoritaWitness

/-! # Recovering a module equivalence and an intertwiner from a common central action -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {B : Type*} [Category* B] [FiniteTensorCategory k B]
    {M N : Type*} [Category.{v} M] [Category.{v} N] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (e : MoritaDualEquivalence (C := C) (D := B) k M)
    (d : MoritaDualEquivalence (C := C) (D := B) k N)
    (H : Center C ⥤ Bᴹᵒᵖ) [H.Monoidal]
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
local notation "R" => e.equiv.functor
local notation "S" => d.equiv.functor
local notation "J" => centerAction C M k
local notation "L" => centerAction C N k
local notation "U" => Center.forget (DualModuleCategory C M k)
local notation "V" => Center.forget (DualModuleCategory C N k)

variable (p : MonoidallyIsomorphic (centerAction C M k ⋙ Center.forget (DualModuleCategory C M k))
      (H ⋙ e.equiv.functor))
    (q : MonoidallyIsomorphic (centerAction C N k ⋙ Center.forget (DualModuleCategory C N k))
      (H ⋙ d.equiv.functor))
include p q

omit [IsAlgClosed k] in
theorem algebra_of_common_action : Nonempty (ActionEnd.underlying k C M ≅ ActionEnd.underlying k C N) := by
  let := e.equiv.inverseMonoidal
  let K := e.equiv.inverse ⋙ S
  have t : MonoidallyIsomorphic (S) ((R) ⋙ K) := by
    have l : MonoidallyIsomorphic (𝟭 _ ⋙ S) (S) :=
      ⟨(S).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (S).leftUnitor.hom)⟩
    exact l.symm.trans (((unit e.equiv).whiskerRight _).trans (assoc _ _ _))
  have a : MonoidallyIsomorphic ((L) ⋙ V) (((J) ⋙ U) ⋙ K) :=
    q.trans <| (t.whiskerLeft H).trans <| (assoc _ _ _).symm.trans (p.symm.whiskerRight K)
  obtain ⟨i⟩ := TensorFunctor.induced_of_square (ActionEnd.liftAdj k C N)
    (ActionEnd.liftAdj k C M) K a
  exact ⟨(Center.forget C).mapMon.mapIso i⟩

theorem intertwiner_of_common_action
    (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (hx : IsIndecomposableModuleCategory k C M) (hy : IsIndecomposableModuleCategory k C N) :
    ∃ (T : ModuleEquivalence C M N) (_ : T.toFunctor.Linear k)
      (m : DualModuleCategory C N k), IsTensorInvertible m ∧
        Nonempty (Inner.Intertwiner (S) ((R) ⋙ (T.dualEquivalence k).functor) m) := by
  obtain ⟨n,nz⟩ := d.exists_nonzero
  obtain ⟨r,_⟩ := (LocallyFinite.finite_length (k := k) n).exists_epi_simple nz
  let : Nonempty (SimpleClass N) := ⟨r⟩
  obtain ⟨i⟩ := algebra_of_common_action e d H p q
  obtain ⟨T⟩ := ActionEnd.reconstruct ex ey hx hy i
  let lin : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  refine ⟨T,lin,?_⟩
  let := finiteTensorOfExact k ey hy
  let : (L).IsEquivalence := centerActionIsEquivalenceOfFaithful k d.faithful
  have c := (ModuleFunctor.conjugate_action T k).trans <|
    (p.whiskerRight (T.dualEquivalence k).functor).trans (assoc _ _ _)
  exact Inner.of_square (k := k) (L) H ((R) ⋙ (T.dualEquivalence k).functor) (S) c q

end CatLib.CentralEnd
